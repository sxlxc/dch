module
public import DCH.Unified.Merger.SpineBack.Handoff
public import DCH.Merger.GuardLandingWings
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open Overlay Historical Set DisjointCoreCreate.Bridge

/-- The geometric part of a carried contact, independent of its physical address. -/
def Former (S V : Finset Point) (H : Finset Shortcut) (u : Point) :=
  u ∈ ClippedChain V H ∧ u.1 ∈ forwardZone S V H

theorem formerOfFringe {S T V : Finset Point} {H K N : Finset Shortcut} {tab : CandidateTable S}
    {oldTab : CandidateTable V} {a b i j : SiteEnd S V H} {p q : SiteEnd S T H}
    {l r u : Point} {view : SpliceView} {hist : Sites tab a b} {part : hist.Local i j}
    {prior : Opposite (K:=K) oldTab hist.bands} {after_ : Sites tab p q} {n : ℕ}
    {patch : ArchivePatch part after_ n}
    (fr : FringeInput part prior view l r T) (br : patch.Brackets l r)
    (earlier : u ∈ ClippedChain T H) (now : u ∈ ClippedChain T N) (zone : u.1 ∈ forwardZone S T N)
    (out : u.1 ∉ Icc i.point.1 j.point.1) : Former S V H u := by
  obtain ⟨m,z,_⟩ := fr.pin_frame br earlier now zone out
  exact ⟨m,z⟩

/-- The edited direction only needs the intermediate clipped contact,
the archive brackets, and exclusion from the open work region with its ends. -/
inductive Wing (S V T : Finset Point) (H : Finset Shortcut) (u : Point) : Prop
  | outside {K : Finset Shortcut} {tab : CandidateTable S} {oldTab : CandidateTable V}
      {a b i j : SiteEnd S V H} {p q : SiteEnd S T H} {l r : Point} {view : SpliceView}
      {hist : Sites tab a b} {part : hist.Local i j} {prior : Opposite (K:=K) oldTab hist.bands}
      {after_ : Sites tab p q} {n : ℕ} {patch : ArchivePatch part after_ n}
      (fr : FringeInput part prior view l r T) (br : patch.Brackets l r)
      (earlier : u ∈ ClippedChain T H) (out : u.1 ∉ Icc i.point.1 j.point.1)

theorem Wing.former {S V T H u N} (a : Wing S V T H u)
    (m : u ∈ ClippedChain T N) (zone : u.1 ∈ forwardZone S T N) : Former S V H u := by
  cases a with
  | outside fr br earlier out => exact formerOfFringe fr br earlier m zone out

abbrev PairAt (τ : Params) (A : Inputs) (x : Data) (d : Bool) :=
  History.Pair τ (A.side (!d)).toFinset (A.side d).toFinset
    (x.family τ d) (x.family τ (!d)) (History.plain x (!d)) (History.plain x d)

/-- The same cut row owns the entry vertex before and after the edit. -/
def SurvivingEntry (old x : Data) (d : Bool) (a v : Loc) : Prop :=
  ∃ k ∈ old.cuts d, ∃ j ∈ x.cuts d, k.addr = j.addr ∧ k.symbolic = j.symbolic ∧
    (∃ l, Consecutive (old.lane d) l a ∧ l.shortcut ≠ some k.addr ∧ a.shortcut = some k.addr) ∧
    (∃ l, Consecutive (x.lane d) l v ∧ l.shortcut ≠ some j.addr ∧ v.shortcut = some j.addr)

def CarriedContact (side : Bool) (old x : Data) (τ : Params) (A B : Inputs)
    (d : Bool) (a v : Loc) : Prop :=
  (v.eval τ ∈ ClippedChain (B.side d).toFinset (x.family τ d) ∧
    (if d = side then (A.side (!d)).toFinset = (B.side (!d)).toFinset ∧
        Wing (B.side (!d)).toFinset (A.side d).toFinset (B.side d).toFinset (old.family τ d) (a.eval τ)
      else Former (A.side (!d)).toFinset (A.side d).toFinset (old.family τ d) (a.eval τ))) ∨
  (SurvivingEntry old x d a v ∧
    (a.eval τ).1 ∈ forwardZone (A.side (!d)).toFinset (A.side d).toFinset (old.family τ d))

/-- A surviving vertex carries its cache value and keeps its containing cell address. -/
def Survivor (side : Bool) (old x : Data) (τ : Params) (A B : Inputs) (c : Columns) (prior h : Heap)
    (d : Bool) (v : Loc) (z : SiteData) :=
  ∃ a ∈ old.lane d, a.eval τ = v.eval τ ∧ CarriedContact side old x τ A B d a v ∧
    (∃ P : PairAt τ A old d, (a.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1) ∧
    (∀ y ∈ spine old, (a.eval τ).1 ∈ Ico (c.lo y) (c.hi y) → y.addr = z.addr) ∧
    ∀ row, prior.lookup a.cache = some row → ∃ q, h.lookup v.cache = some q ∧ q 8 = row 8

def Coverage (side : Bool) (old x : Data) (w : Window) (τ : Params) (A B : Inputs)
    (c : Columns) (prior h : Heap) :=
  ∀ d, ∀ P : PairAt τ B x d, ∀ v ∈ x.lane d,
    PinnedVertex τ B x d v →
    (v.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1 →
    (v.eval τ).1 ∈ forwardZone (B.side (!d)).toFinset (B.side d).toFinset (x.family τ d) →
    ∀ z ∈ spine x, (v.eval τ).1 ∈ Ico ((Axis.columns τ B x).lo z) ((Axis.columns τ B x).hi z) →
      (v ∈ w.clipped d ∧ z ∈ w.band.mid) ∨
      (v ∉ w.clipped d ∧ Survivor side old x τ A B c prior h d v z)

theorem recoverPins {side old x w τ A B c prior h} (geo : Geometry τ A old prior c)
    (cover : Coverage side old x w τ A B c prior h) :
    PinFrame x w τ B (Axis.columns τ B x) h := by
  intro d P v mv live span zone z mz pos
  rcases cover d P v mv live span zone z mz pos with m|⟨out,a,ma,ev,contact,⟨Q,rng⟩,same,kept⟩
  · exact .inl m
  have before : PinnedVertex τ A old d a ∧
      (a.eval τ).1 ∈ forwardZone (A.side (!d)).toFinset (A.side d).toFinset (old.family τ d) := by
    rcases contact with ⟨clip,fringe⟩ | ⟨⟨k,mk,_,_,_,_,entry,_⟩,prev⟩
    · have former : Former (A.side (!d)).toFinset (A.side d).toFinset (old.family τ d) (a.eval τ) := by
        split at fringe
        · rw [fringe.1]
          rw [←ev] at clip zone
          exact fringe.2.former clip zone
        exact fringe
      exact ⟨.inl former.1,former.2⟩
    · exact ⟨.inr ⟨k,mk,entry⟩,prev⟩
  obtain ⟨was,prev⟩ := before
  obtain ⟨e,ld,y,my,eq,lt,_,lk,ptr⟩ := geo.pins d Q a ma was rng prev
  obtain ⟨row,rd,hit⟩ := kept _ lk
  have addr := same y my ⟨eq.le.trans ld.le,lt⟩
  exact .inr ⟨out,row,rd,hit.trans (ptr.trans (congrArg Word.ptr addr))⟩

end DCH.Unified.Merger.SpineBack
