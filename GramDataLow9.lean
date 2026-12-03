import GramDataLow9Part0
import GramDataLow9Part1
import GramDataLow9Part2
import GramDataLow9Part3
import GramDataLow9Part4
import GramDataLow9Part5
import GramDataLow9Part6
import GramDataLow9Part7

namespace ChenLin.GramDataLow9
open ChenLin.GramCells Tree
def table : Tree := (z (z (q GramDataLow9Part0.table GramDataLow9Part1.table) (q GramDataLow9Part2.table GramDataLow9Part3.table)) (z (q GramDataLow9Part4.table GramDataLow9Part5.table) (z GramDataLow9Part6.table GramDataLow9Part7.table)))
theorem checked : verify false 8 table (root (1073/5000) (23/100))=true := by
  rw [show root (1073/5000) (23/100)=⟨⟨14747199707,15805479650⟩,⟨0,68719476736⟩,⟨0,68719476736⟩⟩ by decide +kernel]
  unfold table
  exact (verify_z (verify_z (verify_q GramDataLow9Part0.checked GramDataLow9Part1.checked) (verify_q GramDataLow9Part2.checked GramDataLow9Part3.checked)) (verify_z (verify_q GramDataLow9Part4.checked GramDataLow9Part5.checked) (verify_z GramDataLow9Part6.checked GramDataLow9Part7.checked)))
#print axioms checked
end ChenLin.GramDataLow9
