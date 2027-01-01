<?php

if (PHP_VERSION !== '8.5.3' || PHP_INT_SIZE !== 8 || ini_get('short_open_tag')) {
    throw new RuntimeException('Expected 64-bit PHP 8.5.3 with short tags off');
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
    echo implode(' ', [$kind, 6 + strlen($spelling), $parse, ...unpack('C*', $text)]), "\n";
}

$starts = str_split('#!$%&()*+,-./:;<=>?@[]^{}|~');
foreach ([...$starts, '<<', '>>', '??', '==', '!=', '<=', '?-', '..', '**'] as $prefix) {
    probe($prefix);
    for ($b = 0; $b < 256; ++$b) {
        probe($prefix . chr($b));
    }
}
