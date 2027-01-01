<?php

function vocabulary(): array
{
    $words = [];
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
    $words['die'] = T_EXIT;
    if (count($words) !== 80) {
        throw new RuntimeException('Incomplete keyword inventory');
    }
    return $words;
}

function variants(string $word): Generator
{
    $letters = [];
    for ($i = 0; $i < strlen($word); ++$i) {
        if ($word[$i] >= 'a' && $word[$i] <= 'z') {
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
        yield $variant;
    }
}

function spellings(): Generator
{
    foreach (vocabulary() as $word => $id) {
        foreach (variants($word) as $variant) {
            yield [$variant, $id];
        }
        foreach (['_', '0', "\x80", "\xff"] as $suffix) {
            yield [$word . $suffix, T_STRING];
        }
    }
}
