import Spec.TypeScript.Combinators
import Spec.TypeScript.Grammar

namespace seedbed_typescript.parser

export Spec.TypeScript.Initial
  (bindReply markReply optReply bindReply_assoc bindReply_pure eval_seq eval_map eval_opt eval_tag
   eval_here eval_ref choiceReply eval_choice cutReply eval_cut attemptReply eval_attempt eval_many)

end seedbed_typescript.parser
