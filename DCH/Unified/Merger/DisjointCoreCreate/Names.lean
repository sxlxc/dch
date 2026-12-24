module
public import DCH.Unified.Merger.DisjointCoreCreate.Links
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open Filter
variable {d : Directory} {I : Inputs} {xs ys out : List Loc}

def lane (xs ys : List Loc) (b : Bool) := if b then ys else xs

def IsName (I : Inputs) (xs ys : List Loc) (p : Point) (v : Loc) :=
  v ∈ lane xs ys (Tie.leader I ∅ p) ∧ v.point = real ∅ (Tie.leader I ∅ p) p

def locate (I : Inputs) (xs ys : List Loc) (p : Point) : Loc :=
  if m : ∃ v, IsName I xs ys p v then m.choose
  else ⟨0,none,0,0,false,guardPt .outer false,none,none⟩

def name (I : Inputs) (xs ys : List Loc) (p : Point) := (locate I xs ys p).addr

theorem located (l : xs.map Loc.point = source I ∅ false) (r : ys.map Loc.point = source I ∅ true)
    (p : Point) (m : p ∈ I.visible) : IsName I xs ys p (locate I xs ys p) := by
  have live := Tie.leader_mem ∅ (Tie.visible_point m)
  have key (b : Bool) (mb : p ∈ I.side b) : real ∅ b p ∈ (lane xs ys b).map Loc.point := by
    cases b
    · change _ ∈ xs.map Loc.point
      rw [l]
      exact .tail _ (List.mem_append_left _ (.tail _ (List.mem_append_left _
        (List.mem_map_of_mem mb))))
    change _ ∈ ys.map Loc.point
    rw [r]
    exact .tail _ (List.mem_append_left _ (.tail _ (List.mem_append_left _
      (List.mem_map_of_mem mb))))
  have h : ∃ v, IsName I xs ys p v := List.mem_map.mp (key _ live)
  rw [locate,dite_eq_left h]
  exact h.choose_spec

theorem IsName.mem {v : Loc} {p : Point} (a : IsName I xs ys p v) : v ∈ xs ++ ys := by
  have m := a.1
  unfold lane at m
  split at m
  · exact List.mem_append_right _ m
  exact List.mem_append_left _ m

theorem IsName.eval {v : Loc} {p : Point} (a : IsName I xs ys p v) (t : Params) :
    v.eval t = (Tie.image t.2 ∘ Tie.key I ∅) p := by
  rw [Loc.eval,a.2,Function.comp_apply,Tie.key]
  cases Tie.leader I ∅ p <;> simp [real,Tie.mark,TaggedPoint.eval]

theorem IsName.finite {v : Loc} {p : Point} (a : IsName I xs ys p v) :
    SymbolicBridge.reportable v.point = true := by
  rw [a.2];cases Tie.leader I ∅ p <;> simp [real,SymbolicBridge.reportable,Tag.isFinite]

theorem middle_eq {all_ us vs : List Loc} {t : Params}
    (nd : (all_.map (Loc.eval t)).Nodup) (a : us ⊆ all_) (b : vs ⊆ all_)
    (e : us.map (Loc.eval t) = vs.map (Loc.eval t)) : us = vs := by
  induction us generalizing vs with
  | nil => simpa using e
  | cons u us ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨eq,tail⟩ := List.cons.inj e
      exact congrArg₂ List.cons (List.inj_on_of_nodup_map nd (a List.mem_cons_self)
        (b List.mem_cons_self) eq)
        (ih (fun _ m => a (.tail _ m)) (fun _ m => b (.tail _ m)) tail)

theorem decompose (legal : I.Legal) (l : xs.map Loc.point = source I ∅ false)
    (r : ys.map Loc.point = source I ∅ true) (a : Hull I xs ys out) :
    ∃ pre post, pre.length = 3 ∧ post.length = 3 ∧
      out = pre ++ I.visible.map (locate I xs ys) ++ post := by
  have L := l.trans (initial_sources I).1
  have R' := r.trans (initial_sources I).2
  obtain ⟨t,⟨nd,_⟩,vis,pre,post,pl,ql,shape⟩ := ((eval_unique legal L R').and
    (a.visible.and (TieBookWrapper.paddedVisible I ∅))).exists
  obtain ⟨us,vs,eq,up,vq⟩ := List.map_eq_append_iff.mp (vis.trans shape)
  obtain ⟨as_,bs,split,ap,bp⟩ := List.map_eq_append_iff.mp up
  rw [split] at eq
  have sub : bs ⊆ xs ++ ys := by
    intro x mx
    apply a.subset
    rw [eq];exact List.mem_append_left _ (List.mem_append_right _ mx)
  have chosen := located l r
  have same : bs = I.visible.map (locate I xs ys) := by
    refine middle_eq nd sub ?_ ?_
    · intro v m
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
      exact (chosen p mp).mem
    rw [bp,List.map_map]
    exact List.map_congr_left fun p m => ((chosen p m).eval t).symm
  exact ⟨as_,vs,by rw [← pl,← ap,List.length_map],by rw [← ql,← vq,List.length_map],
    by rw [eq,same]⟩

end DCH.Unified.Merger.DisjointCoreCreate
