module
public import DCH.Unified.Merger.SpineCore.ChordCount
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}
  {a e p q : SiteEnd S V H} {table : CandidateTable S} {d : Bool} {y mid : ℝ}
  {A I : Inputs} {x : Data} {b : Bool} {c : Columns} {z : SiteData}
open Cross (Stu Model)
variable {w : History.Guarded τ S V T H L ss us v l r own} {query : Point} {bound : ℝ}
variable {k : Shortcut} {u : Point} {P : History.Pair τ S V H L ss us}

open Exchange (inside Record)

theorem recorded (s : Sites table p q) {t : Record table V H}
    (mem : t ∈ inside s) : t.hi ∈ s.records := by
  induction s with
  | done => contradiction
  | step cell _ ih =>
    cases cell with
    | forward =>
      rcases List.mem_cons.mp mem with rfl|m
      · exact List.mem_cons_self
      exact .tail _ (ih m)
    | reverse => exact .tail _ (ih mem)

theorem row_of {α β : Type} {R : α → β → Prop} {as bs} {v : β}
    (al : List.Forall₂ R as bs) (mem : v ∈ bs) : ∃ t ∈ as, R t v := by
  induction al with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨_,n,ok⟩ := ih m
    exact ⟨_,.tail _ n,ok⟩

abbrev PairAt (τ : Params) (A : Inputs) (x : Data) (b : Bool) :=
  History.Pair τ (Stu A (!b)) (Stu A b) (x.family τ b) (x.family τ (!b))
    (History.plain x (!b)) (History.plain x b)

theorem Hidden.pool {left first right : Point}
    (h : Hidden (Stu A b) (x.family τ b) k left first u right)
    (F : CutFaces (Stu A b) (x.family τ b) k left first u)
    (m : Model τ A I x c) (P : PairAt τ A x b) (lo : F.left.1 ≤ y)
    (lower : ∀ t ∈ Ioc y u.1, roof (UpperChain (Stu A (!b))) t < roof (UpperChain (Stu A b)) t) :
    ∃ pool : Finset ℝ, pool.card ≤ 5 ∧
      ∀ z ∈ spine x, c.hi z ∈ Ioc y u.1 → c.hi z ∈ pool := by
  let Q := P.archive.certs.filter fun a => a.origin.1 ∈ Ioc y u.1
  refine ⟨Q.image (fun a => a.origin.1),Finset.card_image_le.trans
    (h.count F P.archive.apart lo),?_⟩
  intro z mz p
  have pol : z.polarity = !b := by
    by_contra bad
    have same : z.polarity = b := by cases b <;> simpa using bad
    obtain ⟨t,lo,hi⟩ := exists_between (max_lt (m.shape.order.width _ mz) p.1)
    have mt : t ∈ Ioc y u.1 := ⟨(max_lt_iff.mp lo).2,hi.le.trans p.2⟩
    exact lt_asymm (m.band mz same t ⟨(max_lt_iff.mp lo).1,hi⟩)
      (lower t mt)
  have plain := m.plain mz pol
  obtain ⟨t,mt,corr⟩ := row_of P.ordinary plain
  have eq := (m.shape.bounds b _ plain _ _ corr.low corr.high).2
  have mem := (P.archive.index _).mpr (List.mem_cons_of_mem _ (recorded P.archive mt))
  rw [eq] at p ⊢
  cases ee : t.hi with
  | equality i =>
    rw [ee] at p
    exact ((lower _ p).ne (Seeding.common P.strip i (P.range i))).elim
  | selected a =>
    rw [ee] at mem p
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨selected_mem mem,p⟩,rfl⟩

end Seek

end DCH.Unified.Merger.SpineCore
