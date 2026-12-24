module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WestExcursion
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
open TwoPhaseEngine
namespace Excursion
open Cursor
variable {x y : Data} {d : Bool} {h : Heap} {v w a b : Loc} {c : Cut} {n : ℕ}
  {pre post mid raw : List Loc} {keep : Loc → Bool}

theorem steps (p : Physical x h d) (split : x.lane d = pre ++ v :: post)
    (small : Thin x d keep n) (safe : ¬scalarTag h v.addr) (m : ℕ) :
    ∃ l more q, Walk h false m v q ∧ x.lane d = l ++ q :: more ∧
      ∀ test : Loc → Bool, (∀ z, test z = true → keep z = true) →
        ((q::more).filter test).length ≤ ((v::post).filter test).length + m*(n+1) := by
  induction m generalizing pre post v with
  | zero => exact ⟨_,_,_,.nil,split,by simp⟩
  | succ m ih =>
    obtain ⟨_,_,_,hop,ok,next,extra⟩ := step p split small safe
    obtain ⟨l,more,q,go,final,bound⟩ := ih next ok
    refine ⟨l,more,q,.cons hop go,final,?_⟩
    intro test sub
    rw [Nat.succ_mul]
    specialize extra test sub
    specialize bound test sub
    omega

theorem length_below {τ : Params} {t : ℝ} {m : ℕ}
    (p : Physical x h d) (mv : v ∈ x.lane d) (mw : w ∈ x.lane d)
    (unique : ((x.lane d).map Loc.addr).Nodup)
    (ord : (x.lane d).Pairwise (fun u v => (u.eval τ).1 < (v.eval τ).1))
    (small : Thin x d keep n) (safe : ¬scalarTag h v.addr) (go : Walk h false m v w) (bound : t ≤ (v.eval τ).1) :
    ∃ l more, x.lane d = l ++ w :: more ∧
      ((w::more).filter fun z => keep z && decide ((z.eval τ).1 < t)).length ≤ m*(n+1) := by
  obtain ⟨pre,post,split⟩ := List.append_of_mem mv
  obtain ⟨left,more,q,run,eq,charge⟩ := steps p split small safe m
  have hit : q ∈ x.lane d := by simp [eq]
  have addr := Block.GuardRegister.walk_addr run go rfl
  have same : q = w := List.inj_on_of_nodup_map unique hit mw addr
  subst q
  let test := fun z : Loc => keep z && decide ((z.eval τ).1 < t)
  have zero : (v::post).filter test = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z mz
    have ge : (v.eval τ).1 ≤ (z.eval τ).1 := by
      rcases List.mem_cons.mp mz with rfl|m
      · exact le_rfl
      rw [split] at ord
      exact ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 z m).le
    simp [test,(bound.trans ge).not_gt]
  specialize charge test (fun _ h => (Bool.and_eq_true _ _ |>.mp h).1)
  rw [zero,List.length_nil,zero_add] at charge
  exact ⟨left,more,eq,charge⟩

end Excursion

end DCH.Unified.Merger.PhysMergerFinal.Finish
