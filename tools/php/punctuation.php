<?php

if (PHP_VERSION !== '8.5.3' || PHP_INT_SIZE !== 8 || ini_get('short_open_tag')) {
    throw new RuntimeException('Expected 64-bit PHP 8.5.3 with short tags off');
}

function emit(string $src, int $start, int $kind, string $spelling, int $parse): void
{
    $stop = $start + strlen($spelling);
    echo implode(' ', [$start, $kind, $stop, $parse, ...unpack('C*', $src)]), "\n";
}

function probe(string $text): void
{
    $src = '<?php ' . $text;
    $raw = token_get_all($src);
    $token = $raw[1];
    [$kind, $spelling] = is_string($token) ? [ord($token), $token] : $token;
    if ($raw[0] !== [T_OPEN_TAG, '<?php ', 1] || !str_starts_with($text, $spelling)) {
        throw new RuntimeException('Unexpected token position for ' . bin2hex($src));
    }
    $parse = 0;
    try {
        if (token_get_all($src, TOKEN_PARSE) !== $raw) {
            throw new RuntimeException('Changed tokens for ' . bin2hex($src));
        }
        $parse = 1;
    } catch (ParseError) {
    }
    emit($src, 6, $kind, $spelling, $parse);
}

$starts = str_split('#!$%&()*+,-./:;<=>?@[]^{}|~');
foreach ([...$starts, '<<', '>>', '??', '==', '!=', '<=', '?-', '..', '**'] as $prefix) {
    if (strlen($prefix) === 1) {
        probe($prefix);
    }
    for ($b = 0; $b < 256; ++$b) {
        probe($prefix . chr($b));
    }
}

foreach ([
    '(int)$x;', "( \tInT )1;", '(int2);', "(int\n);",
    "<<<DOC\ntext\nDOC;\n", "<<<'ID'\r\ntext\r\nID;\r\n", "<<< \t\"ID\"\ntext\nID;\n",
    "<<<9\n", "<<<DOC", "<<<'ID\"\n",
] as $text) {
    probe($text);
}

$src = file_get_contents(__DIR__ . '/../../crates/seedbed_php/resources/punctuation.php');
$raw = token_get_all($src);
if (token_get_all($src, TOKEN_PARSE) !== $raw) {
    throw new RuntimeException('Unexpected parser feedback in punctuation fixture');
}
$seen = [];
$offset = 0;
foreach ($raw as $token) {
    [$kind, $text] = is_string($token) ? [ord($token), $token] : $token;
    if ($text === '' || substr($src, $offset, strlen($text)) !== $text) {
        throw new RuntimeException("Unexpected spelling at $offset");
    }
    if (!in_array($kind, [T_OPEN_TAG, T_WHITESPACE, T_VARIABLE, T_LNUMBER, T_STRING, T_CLASS], true)
        && !isset($seen[$kind][$text])) {
        emit($src, $offset, $kind, $text, 1);
        $seen[$kind][$text] = true;
    }
    $offset += strlen($text);
}
if ($offset !== strlen($src)) {
    throw new RuntimeException('Missing tokens at end of punctuation fixture');
}
