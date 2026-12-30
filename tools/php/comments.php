<?php

if (PHP_VERSION !== '8.5.3' || PHP_INT_SIZE !== 8 || ini_get('short_open_tag')) {
    throw new RuntimeException('Expected 64-bit PHP 8.5.3 with short tags off');
}

function probe(string $suffix, string $operator = '', bool $parse = true): void
{
    $property = $operator !== '';
    $prefix = $property ? '<?php $x' . $operator : '<?php ';
    $source = $prefix . $suffix;
    $raw = token_get_all($source);
    $token = $raw[$property ? 3 : 1] ?? null;
    $comment = is_array($token) && in_array($token[0], [T_COMMENT, T_DOC_COMMENT], true);
    $kind = $comment ? $token[0] : 0;
    $start = strlen($prefix);
    $stop = $comment ? $start + strlen($token[1]) : 0;
    $unfinished = false;
    if ($parse) {
        try {
            if (token_get_all($source, TOKEN_PARSE) !== $raw) {
                throw new RuntimeException('Changed tokens for ' . bin2hex($source));
            }
        } catch (ParseError $error) {
            if (!$comment || $error->getMessage() !== 'Unterminated comment starting line 1') {
                throw $error;
            }
            $unfinished = true;
        }
    }
    $row = [$kind, $stop, $start, (int) $property, (int) $parse, (int) $unfinished];
    echo implode(' ', [...$row, ...unpack('C*', $suffix)]), "\n";
}

foreach ([
    '#', '//', '/*', '/*/', '/**/', '/*** */', "/**\t", "/**\r\n*/",
    "/**\v*/", "/*\0*/", '/* ?> */', '/** doc */ /* tail */', '//??>',
    "//foo?>\r\n", "#\0?\r\n", '#[A] function f() {}',
] as $suffix) {
    probe($suffix);
}
foreach (['->', '?->'] as $operator) {
    probe("#[A]\nname;", $operator);
    probe("/** doc */name;", $operator);
}
for ($pair = 0; $pair < 65536; ++$pair) {
    $bytes = pack('n', $pair);
    $line = $bytes[0] !== "\r" && $bytes[0] !== "\n";
    probe('/*' . $bytes);
    probe('//' . $bytes, parse: $line);
    probe('#' . $bytes, parse: $line && $bytes[0] !== '[');
}
