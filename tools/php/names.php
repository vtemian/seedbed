<?php

if (PHP_VERSION !== '8.5.3' || PHP_INT_SIZE !== 8 || ini_get('short_open_tag')) {
    throw new RuntimeException('Expected 64-bit PHP 8.5.3 with short tags off');
}

function probe(int $mode, string $bytes, bool $nullsafe = false): void
{
    $prefix = $mode === 0 ? ($nullsafe ? '<?php $x?->' : '<?php $x->') : '<?php ';
    $source = $prefix . $bytes . ';';
    $raw = token_get_all($source);
    $token = $raw[$mode === 0 ? 3 : 1];
    $kinds = match ($mode) {
        0 => [T_STRING],
        1 => [T_VARIABLE],
        2 => [T_STRING, T_NAME_FULLY_QUALIFIED, T_NAME_RELATIVE, T_NAME_QUALIFIED, T_NS_SEPARATOR],
    };
    $start = strlen($prefix);
    $kind = is_array($token) && in_array($token[0], $kinds, true) ? $token[0] : 0;
    $stop = $kind === 0 ? 0 : $start + strlen($token[1]);
    $parse = $kind !== T_NS_SEPARATOR && $stop === $start + strlen($bytes);
    if ($parse && token_get_all($source, TOKEN_PARSE) !== $raw) {
        throw new RuntimeException('Changed tokens for ' . bin2hex($source));
    }
    echo implode(' ', [$mode, $start, $kind, $stop, (int) $parse, ...unpack('C*', $source)]), "\n";
}

for ($pair = 0; $pair < 65536; ++$pair) {
    $bytes = pack('n', $pair);
    probe(0, $bytes);
    probe(1, '$' . $bytes);
}
foreach (['if\Then', 'echo', 'namespace\X', '__HaLt_CoMpIlEr'] as $property) {
    probe(0, $property, true);
}
for ($mask = 0; $mask < 512; ++$mask) {
    $word = 'namespace';
    for ($i = 0; $i < 9; ++$i) {
        if (($mask >> $i) & 1) {
            $word[$i] = strtoupper($word[$i]);
        }
    }
    probe(2, $word . '\X');
    probe(2, $word . '2\Foo');
    probe(2, '\\' . $word . '\Bar');
}
foreach ([
    'X', 'foo', 'A\_7\9', "\\\xff\\B\\", '\\\\a', 'A\\\\b', '\\9', '\\', 'X\\',
    'foo\echo', 'A\B\C\D', "Q\0\\X", "\xff\\a", 'X9', 'A\if\class',
] as $name) {
    probe(2, $name);
}
