module

public import DCH.Unified.Merger.SiteWorklist.Ray
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Ray
open SymbolicApply PerturbCmp
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)

/-- The first vertex at or below the ray and its predecessor bracket the
exit. The exclusive stop may itself be an alignment outside the slice. -/
def remainder (ray : SymShortcut) (vs : List Vertex) :=
  vs.dropWhile (fun v => strictlyAbove v.point ray)

def previous (ray : SymShortcut) (prev : Word) : List Vertex → Word
  | [] => prev
  | v::vs => if strictlyAbove v.point ray then previous ray (.ptr v.addr) vs else prev

def Keep (s t : Splitter.Mem) :=
  t.heap = s.heap ∧ ∀ j : Fin 32, j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 29 → t.reg j = s.reg j

theorem scan_runs {s : Splitter.Mem} {ray : SymShortcut} {vs : List Vertex} {back : Bool}
    {stop : Word} (chain : Chain s.heap back stop vs) (cur : s.reg 1 = front stop vs)
    (line : MergerReplace.Probe.Line s.heap (s.reg 4) ray)
    (end_ : s.reg 5 = stop) (nil : s.reg 27 = .nil) (go : s.reg 29 ≠ .nil) :
    ∃ t, Run (scan back) s t
        (fee*(vs.length-(remainder ray vs).length+1)+1) s.size ∧
      Keep s t ∧ t.reg 1 = front stop (remainder ray vs) ∧
      t.reg 3 = previous ray (s.reg 3) vs ∧ t.reg 29 = .nil := by
  have ne : s.reg 29 ≠ s.reg 27 := nil.symm ▸ go
  have minFee : 8 ≤ fee := by unfold fee;omega
  induction vs generalizing s with
  | nil =>
    let t := s.put 29 .nil
    have h : ((Step.clear 29 : Splitter.Micro).toRoutine 27).Runs s t 1 s.size :=
      (Step.sound _ _ rfl).1
    have first : Run (body back) s t 2 s.size :=
      (Run.yes (cur.trans end_.symm) (lifted h)).mono le_rfl (by simp)
    have done_ : t.reg 29 = t.reg 27 := by simp +decide [t,Store.put,nil]
    have sz : t.size = s.size := rfl
    refine ⟨t,(moreLoop ne first (doneLoop done_)).mono
      (by simp [remainder];omega) (by omega),⟨rfl,?_⟩,cur,rfl,by simp [t,Store.put]⟩
    exact fun _ _ _ _ n => Function.update_of_ne n ..
  | cons v vs ih =>
    have run := body_runs chain cur line end_ nil
    cases e : strictlyAbove v.point ray
    · rw [e] at run
      let t := next s false (front stop vs)
      have done_ : t.reg 29 = t.reg 27 := by simp +decide [t,next,Store.put,nil]
      have sz : t.size = s.size := rfl
      have rem : remainder ray (v::vs) = v::vs := by simp [remainder,e]
      rw [rem,previous,ite_eq_right (by simp [e])]
      change Run _ _ t _ _ at run
      refine ⟨t,(moreLoop ne run (doneLoop done_)).mono (by simp;omega) (by omega),
        ⟨rfl,?_⟩,cur,rfl,by simp [t,next,Store.put]⟩
      intro j _ b _ d
      simp [t,next,Store.put,b,d]
    · rw [e] at run
      let t := next s true (front stop vs)
      have sz : t.size = s.size := rfl
      have nt : t.reg 29 ≠ t.reg 27 := ne
      obtain ⟨u,more,⟨heap,k⟩,x,y,z⟩ := ih (s:=t) chain.2.2
        (by simp [t,next,Store.put]) line end_ nil go nt
      have rem : remainder ray (v::vs) = remainder ray vs := by simp [remainder,e]
      have le : (remainder ray vs).length ≤ vs.length := (List.dropWhile_suffix (l:=vs) (fun v => strictlyAbove v.point ray)).length_le
      rw [rem,previous,ite_eq_left e]
      change Run _ _ t _ _ at run
      refine ⟨u,(moreLoop ne run more).mono ?_ (by omega),⟨heap,?_⟩,x,?_,z⟩
      · rw [List.length_cons,show vs.length+1-(remainder ray vs).length+1 =
            vs.length-(remainder ray vs).length+1+1 by omega,Nat.mul_add fee (vs.length-(remainder ray vs).length+1) 1,Nat.mul_one]
        omega
      · intro j a b c d
        rw [k j a b c d]
        simp [t,next,Store.put,a,b,c]
      rwa [show t.reg 3 = .ptr v.addr from (show t.reg 3 = s.reg 1 from rfl).trans cur] at y

end Ray

end DCH.Unified.Merger.SiteWorklist
