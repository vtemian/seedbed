if mswindows:
    SETBINARY = ('import msvcrt; msvcrt.setmode(sys.stdout.fileno(), '
                                                'os.O_BINARY);')
else:
    SETBINARY = ''

if mswindows:
    message = (f"import msvcrt; msvcrt.setmode(sys.stdout.fileno(), {flag}"
                                                f"os.O_BINARY);")
else:
    message = ''

if condition_that_is_long_enough:
    result_name = first_function_name(argument_one, argument_two, keyword=argument_three)
else:
    result_name = None

if condition_that_is_long_enough:
    result_name = first_function_name(argument_one, argument_two, key=argument_three_is_long)
else:
    result_name = None

if condition:
    value_name = {"first": 'it\'s', "second": "a\"b", "third": b"\x00\xff", "fourth": 0x10, "five": 1.50}
else:
    value_name = None

if condition:
    value_name = lambda first, /, second=1, *third, fourth, fifth=2, **sixth: (first, second, third, fourth)
else:
    value_name = None

if condition:
    value_name = [item   for   item in   sequence_of_items if item not in excluded if item is not None]
else:
    value_name = [      ]

if condition:
    value_name = "漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字漢字"
else:
    value_name = None

class Outer:
	def method(self):
		if condition_that_is_long_enough_to_push_the_line_over:
			result_name = first_function_name(argument_one, argument_two)
		else:
			result_name = None
