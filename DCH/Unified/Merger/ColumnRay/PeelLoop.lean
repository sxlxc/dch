module
public import DCH.Unified.Merger.ColumnRay.Peel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

def blankSlots : Slots := ⟨none,none,none,none⟩
def initialPeel (p : Word) : Peel := ⟨blankSlots,p,p⟩
def peelInit : Splitter.Micro := .seqList [
  .clear 16,.clear 17,.clear 18,.clear 19,.copy 31 20,.copy 31 21]
def peel : Splitter.Code := .seq 27 (peelInit.toRoutine 27) peelLoop

variable {s : Splitter.Mem} {z : Peel} {x : Data} {b : Bool}
  {pre vs post l m r : List Loc}

theorem peelLoop_runs (live : Direct.Live x s.heap b) (eq : x.lane b = pre ++ vs ++ post)
    (ptr : s.reg 31 = Direct.first (vs ++ post)) (stop : s.reg 30 = Direct.first post)
    (fit : z.fits s) (cls : ∀ v ∈ vs, West v ∨ Inner v ∨ East v) :
    ∃ t, peelLoop.Runs s t (42*vs.length+1) s.size ∧ t.heap = s.heap ∧
      (walk post vs z).fits t := by
  induction vs generalizing s pre z with
  | nil => exact ⟨_,whileNeq_done (ptr.trans stop.symm),rfl,fit⟩
  | cons v vs ih =>
    have ne : s.reg 31 ≠ s.reg 30 := by
      rw [ptr,stop]
      have path := live.forward eq
      intro same
      rw [same] at path
      have := path.unique_length .done
      simp [Direct.points] at this
    obtain ⟨u,go,hu,a,c,d⟩ := peel_one (v:=v) (vs:=vs++post) (pre:=pre)
      live (by simpa using eq) ptr fit (cls v List.mem_cons_self)
    obtain ⟨t,run,ht,out⟩ := ih (s:=u) (hu.symm ▸ live) (pre:=pre++[v])
      (by simpa using eq) c (d.trans stop) a (fun _ h => cls _ (List.mem_cons_of_mem _ h))
    exact ⟨_,(whileNeq_step ne go run).mono (by simp;omega) (by simp [Store.size,hu]),
      ht.trans hu,out⟩

theorem walk_append (a b post : List Loc) (z : Peel) :
    walk post (a++b) z = walk post b (walk (b++post) a z) := by
  induction a generalizing z <;> simp [walk, *]

theorem walk_shape (p : Padding vs l m r) (post : List Loc) :
    let z := walk post vs (initialPeel (Direct.first (vs++post)))
    z.g.left = l ∧ z.g.right = r ∧ z.start = Direct.first (m++(r++post)) ∧
      z.stop = Direct.first (r++post) := by
  have west (tail : List Loc) : ∃ g, g.left = l ∧ g.c = none ∧ g.d = none ∧
      walk tail l (initialPeel (Direct.first (l++tail))) =
        (⟨g,Direct.first tail,Direct.first tail⟩ : Peel) := by
    have := p.lsize
    have h := p.west
    match l with
    | [] => exact ⟨blankSlots,rfl,rfl,rfl,rfl⟩
    | [v] => exact ⟨⟨none,some v,none,none⟩,rfl,rfl,rfl,by
        simp [walk,Peel.add,h,initialPeel,blankSlots]⟩
    | [v,w] => exact ⟨⟨some v,some w,none,none⟩,rfl,rfl,rfl,by
        simp [walk,Peel.add,h,initialPeel,blankSlots]⟩
    | _::_::_::_ => simp at this
  have middle (ys : List Loc) (z : Peel) (h : ∀ v ∈ ys, Inner v)
      (stop : z.stop = Direct.first (ys++(r++post))) :
      walk (r++post) ys z = {z with stop := Direct.first (r++post)} := by
    induction ys generalizing z with
    | nil => simp [walk,← show z.stop = Direct.first (r++post) from stop]
    | cons v ys ih =>
      have i := h v List.mem_cons_self
      have nw : ¬West v := by unfold Inner at i;norm_num [West,i]
      rw [walk,Peel.add,ite_eq_right nw,ite_eq_left i]
      exact ih _ (fun _ a => h _ (List.mem_cons_of_mem _ a)) rfl
  obtain ⟨g,gl,gc,gd,hg⟩ := west (m++(r++post))
  simp only [p.parts,walk_append,List.append_assoc,hg,middle _ ⟨g,Direct.first (m++(r++post)),Direct.first (m++(r++post))⟩ p.inner rfl]
  have := p.rsize
  have h (v) (a : v ∈ r) : ¬West v ∧ ¬Inner v := by
    have e := p.east _ a
    simp [East] at e
    rcases e with e|e|e|e <;> norm_num [West,Inner,e]
  match r with
  | [] | [_] | [_,_] =>
    simp [walk,Peel.add,fun v m => (h v m).1,fun v m => (h v m).2,Slots.right,gc,gd]
    all_goals exact gl
  | _::_::_::_ => simp at this

end DCH.Unified.Merger.ColumnRay
