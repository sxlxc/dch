module
public import DCH.Unified.Merger.SpineCore.LocateRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

open ArchivePath (State)
open Extract Init
open DisjointCoreFront (Anchors)
open Init.Cross (Model Stu)
open Overlay Historical
variable {τ : Params} {I J A : Inputs} {x : Data} {b flip : Bool}
  {D : DCH.JoinDelete.Physical.Directory} {s t : State} {base g h f : Heap} {root k : ℕ}
  {tab : IncidentTable} {c : Columns} {u : Name} {K G : Finset Point} {p : Point}
  {xs : List Point} {a : Anchors} {lo hi : Loc} {view : SpliceView}
  {pre post : List SiteData} {rows : List (Bool × SiteData)}

namespace Seek

theorem deterministic {P : Routine 124 10} {n k : ℕ} {y : State}
    (a : P.Runs s t n k) (b : P.Runs s y n k) : t = y := by
  obtain ⟨_,l,z,_⟩ := a.call
  obtain ⟨_,r,w,_⟩ := b.call
  exact l.symm.trans ((congrArg P.memory (z.unique w).1).trans r)

def decode : Word → Option ℕ
  | .ptr i => some i
  | _ => none

theorem unpack (l : List ℕ) : (words l).filterMap decode = l := by
  have zero (n : ℕ) : (List.replicate n Word.nil).filterMap decode = [] := by
    simp [decode]
  rw [words,List.filterMap_append,zero,List.append_nil]
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [decode,ih]

def Known (x : Data) (b : Bool) (rows : List (Bool × SiteData)) :=
  ∀ u ∈ rows, u.2 ∈ spine x ∧ u.1 = (u.2.polarity == b)

open PhysMergerStep

theorem known (ov : SpineOverlay x g h) {w : History.GuardAt τ I J K G b x a lo hi view}
    (sl : Slab x b c w rows) : Known x b rows := by
  rintro ⟨flag,z⟩ m
  have inc : z ∈ stream flag rows :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩
  cases flag
  · obtain ⟨l,r,eq⟩ := sl.forward
    have n : z ∈ History.plain x (!b) := by rw [eq];simp [inc]
    rw [←ov.streams] at n
    obtain ⟨hit,pol⟩ := List.mem_filter.mp n
    simp [hit,beq_iff_eq.mp pol]
  obtain ⟨l,r,eq⟩ := sl.backward
  have n : z ∈ History.plain x b := by rw [eq];simp [inc]
  rw [←ov.streams] at n
  obtain ⟨hit,pol⟩ := List.mem_filter.mp n
  exact ⟨hit,pol.symm⟩

theorem stable {more : List (Bool × SiteData)} {l r l' r' : List ℕ}
    (nd : (addresses x).Nodup) (one : Known x b rows) (two : Known x b more)
    (sv : Saved t h root l (ids rows) r) (sv' : Saved t h root l' (ids more) r') :
    rows = more := by
  have eq : ids rows = ids more := by
    rw [←unpack (ids rows),←unpack (ids more),←Extract.recorded sv.data,←Extract.recorded sv'.data]
  clear sv sv'
  induction rows generalizing more with
  | nil => cases more <;> simp_all [ids]
  | cons a as ih =>
    cases more with
    | nil => contradiction
    | cons b' bs =>
      obtain ⟨key,rest⟩ := List.cons.inj eq
      obtain ⟨ma,fa⟩ := one _ List.mem_cons_self
      obtain ⟨mb,fb⟩ := two _ List.mem_cons_self
      have same : a.2 = b'.2 := List.inj_on_of_nodup_map nd ma mb key
      exact congrArg₂ List.cons (Prod.ext (by rw [fa,fb,same]) same)
        (ih (fun _ m => one _ (.tail _ m)) (fun _ m => two _ (.tail _ m)) rest)

end Seek

end DCH.Unified.Merger.SpineCore
