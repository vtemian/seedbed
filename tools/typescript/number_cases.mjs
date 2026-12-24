export function numberCases() {
  const cases = new Set()
  function tails(head, endings) {
    for (const end of endings) cases.add(head + end)
  }

  for (const [markers, digits, invalid] of [
    ['bB', '1010', '2'], ['oO', '0757', '8'], ['xX', 'aBcD', 'g'],
  ]) {
    for (const marker of markers) {
      const prefix = '0' + marker
      tails(prefix, ['', ';', invalid, 'n', '_', '_1', '𐐀'])
      for (const run of ['0', digits, digits.slice(0, 2) + '_' + digits.slice(2)]) {
        tails(prefix + run, ['', 'n', 'N', 'nfoo', invalid, '_', '_' + invalid, '__1', '_n', '.5'])
      }
    }
  }

  for (const head of ['0', '1', '1_000', '0.', '1.2', '.5', '.1_2', '1_2.3_4', '08.1']) {
    for (const marker of ['e', 'E']) {
      for (const sign of ['', '+', '-']) {
        tails(head + marker + sign, ['', '0', '2', '2_3', '_2', '2_', '2__3', '2n', '2nfoo'])
      }
    }
  }

  for (const head of ['0', '1', '1_2', '00', '07', '08', '09', '078', '0080']) {
    tails(head, ['', 'n', '_', '_1', '__2', '.', '..x', '.1', '._1', '.3_', '.5__6e+',
      'e+', 'e2n', '.e2n', 'a\\u{61'])
  }

  for (const head of ['0', '1', '1.', '.5', '1.0', '1e-2', '1.e2', '1_2.3_4e-5_6']) {
    tails(head, ['', ';', 'n', 'nn', 'n0', 'n_', 'N', 'nfoo', 'if', '$', 'π', '𐐀', '\u0301',
      '\u200c', 'n\u200c', 'n\\u0030', '\\u006e', '\\u{6e}', '\\u00', '\\u{61', '\\u{61z',
      'a\\u0062c\\u{64}', 'a\\u{30', 'a\\u{20', 'a\\u00', '𐐀\\u{61z'])
  }
  tails('1n', ['0', '_', 'π', '𐐀', '\\u0061', 'a\\u0062'])
  tails('1234567890123456789012345678901234567890', ['', 'n', '.25', 'e+1000'])
  return cases
}
