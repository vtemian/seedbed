<?php

if (PHP_VERSION !== '8.5.3' || PHP_INT_SIZE !== 8 || ini_get('short_open_tag')) {
    throw new RuntimeException('Expected 64-bit PHP 8.5.3 with short tags off');
}

function vocabulary(): array
{
    $words = ['die' => T_EXIT];
    $path = __DIR__ . '/../../crates/seedbed_php/grammar/symbols.tsv';
    foreach (file($path, FILE_IGNORE_NEW_LINES) as $line) {
        [, $name, $display, $code] = explode("\t", $line);
        $id = (int) $code;
        if ($id < 272 || $id > 354 || in_array($id, [282, 327, 328, 329], true)) {
            continue;
        }
        $word = strtolower(trim($display, "\"'"));
        if (isset($words[$word]) || token_name($id) !== $name) {
            throw new RuntimeException('Invalid keyword row ' . $line);
        }
        $words[$word] = $id;
    }
    if (count($words) !== 80) {
        throw new RuntimeException('Incomplete keyword inventory');
    }
    return $words;
}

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

foreach (vocabulary() as $word => $id) {
    $letters = [];
    for ($i = 0; $i < strlen($word); ++$i) {
        if ($word[$i] !== '_') {
            $letters[] = $i;
        }
    }
    for ($mask = 0; $mask < (1 << count($letters)); ++$mask) {
        $variant = $word;
        foreach ($letters as $bit => $i) {
            if (($mask >> $bit) & 1) {
                $variant[$i] = strtoupper($word[$i]);
            }
        }
        probe($variant, $id);
    }
    foreach (['_', '0', "\x80", "\xff"] as $suffix) {
        probe($word . $suffix, T_STRING);
    }
}
