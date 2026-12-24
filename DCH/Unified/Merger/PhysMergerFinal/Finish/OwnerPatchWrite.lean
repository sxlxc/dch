module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchTest
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace OwnerPatch
open Start.Ticket (caption atEnd Eligible Captured)
open TieBookWrapper (Row)
variable {s t : Bank} {v : Saved} {g h f : Heap} {i : ℕ} {d : Bool} {j : Fin 6} {x : Data}

def tmp : Fin 896 := ⟨64,by decide⟩
def write (j : Fin 6) : Code :=
  .seq tmp (rRead (note j 0) 6 tmp)
    (.seq tmp (rRead tmp 2 tmp)
      (.seq tmp (rWrite tmp 6 (note j 2)) (rWrite tmp 7 (note j 3))))

def route (h : Heap) (v : Saved) (j : Fin 6) (i : ℕ) :=
  ∃ a l k r, v (caption j 0) = .ptr a ∧ h.lookup a = some l ∧ l 6 = .ptr k ∧
    h.lookup k = some r ∧ r 2 = .ptr i

def copy (h : Heap) (i : ℕ) (l r : Word) :=
  updField (updField h (some i) 6 l) (some i) 7 r

theorem tmp_off (i : Fin 64) : Fin.castAdd 832 i ≠ tmp := fun eq => i.isLt.ne (congrArg Fin.val eq)

theorem put (s : Bank) (w : Word) : log (s.put tmp w) = log s := by
  funext i
  exact Function.update_of_ne (tmp_off i) _ _

theorem write_runs (sp : Split s.heap h f) (eq : log s = v)
    (path : route h v j i) (mem : i ∈ h) :
    ∃ t, (write j).Runs s t 7 s.size ∧ log t = v ∧
      Split t.heap (copy h i (v (caption j 2)) (v (caption j 3))) f := by
  obtain ⟨a,l,k,r,first,loc,tab,idx,own⟩ := path
  have ptr : s.reg (note j 0) = .ptr a := (congrFun eq _).trans first
  have one := rRead_runs s _ 6 tmp ptr (sp.read loc)
  let u := s.put tmp (l 6)
  have high : u.reg tmp = .ptr k := by simp [u,Store.put,tab]
  have two := rRead_runs u tmp 2 tmp high (sp.read idx)
  let w := u.put tmp (r 2)
  have target : w.reg tmp = .ptr i := by simp [w,Store.put,own]
  have same : log w = v := (put ..).trans ((put ..).trans eq)
  obtain ⟨old,rd⟩ := Finmap.mem_iff.mp mem
  have third := rWrite_runs w tmp 6 (note j 2) target (sp.read rd)
  have away : i ∉ f := sp.sep i mem
  let row := Function.update old 6 (w.reg (note j 2))
  let z : Bank := ⟨w.reg,s.heap.insert i row⟩
  have next : z.heap.lookup i = some row := Finmap.lookup_insert ..
  have last := rWrite_runs z tmp 7 (note j 3) target next
  have go := Routine.seq_runs tmp one (Routine.seq_runs tmp two (Routine.seq_runs tmp third last))
  have low : w.reg (note j 2) = v (caption j 2) := congrFun same _
  have hi : z.reg (note j 3) = v (caption j 3) := congrFun same _
  refine ⟨_,go.mono le_rfl ?_,same,?_⟩
  · exact max_le le_rfl (max_le le_rfl (max_le le_rfl third.output_size))
  have pair := (sp.insert away row).insert away (Function.update row 7 (z.reg (note j 3)))
  rw [copy,←low,←hi,updField,updField,rd,Finmap.lookup_insert]
  exact pair

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
