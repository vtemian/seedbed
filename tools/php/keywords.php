<?php

if (PHP_VERSION !== '8.5.3' || PHP_INT_SIZE !== 8 || ini_get('short_open_tag')) {
    throw new RuntimeException('Expected 64-bit PHP 8.5.3 with short tags off');
}

require __DIR__ . '/vocabulary.php';

function probe(string $word, int $id): void
{
    [$prefix, $suffix, $index, $parsedId] = match ($id) {
        T_ENUM => ['<?php ', ' X {}', 1, T_ENUM],
        T_HALT_COMPILER => ['<?php ', '();', 1, T_HALT_COMPILER],
        default => ['<?php class C { function ', '() {} }', 9, T_STRING],
    };
    $source = $prefix . $word . $suffix;
    $raw = token_get_all($source);
    $parsed = token_get_all($source, TOKEN_PARSE);
    if ($raw[$index] !== [$id, $word, 1]) {
        throw new RuntimeException('Unexpected raw token for ' . bin2hex($source));
    }
    $raw[$index][0] = $parsedId;
    if ($parsed !== $raw) {
        throw new RuntimeException('Unexpected parser feedback for ' . bin2hex($source));
    }
    echo implode(' ', [$id, ...unpack('C*', $word)]), "\n";
}

foreach (spellings() as [$word, $id]) {
    probe($word, $id);
}
