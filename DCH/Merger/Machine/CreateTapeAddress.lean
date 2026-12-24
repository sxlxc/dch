module

public import DCH.Merger.CreateTapeSources
public import DCH.Merger.Machine.CreateCutFields
import Mathlib.Tactic

/-! Read source-edge labels at the sampled inputs directly from their addresses and one successor field. The terminal input has no outgoing half-open source edge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

/-- A present address points to a source cell. -/
def SourceAddr (xs : List Cell) (i : Option ℕ) := ∀a,i=some a → ∃v∈xs,v.addr=a

def atAddr (heap : Storage) (addr : Option ℕ) : EdgeNames := do
  let i ← addr
  let j ← follow heap i 1
  return (i,j)

theorem SourceAddr.next {i} (h : SourceAddr xs i) (path : Thread heap root xs) :
    SourceAddr xs (i.bind (fun a => follow heap a 1)) := by
  intro j hj
  cases i with
  | none => cases hj
  | some a =>
    obtain ⟨v,m,rfl⟩ := h _ rfl
    obtain ⟨l,r,split⟩ := List.append_of_mem m
    change follow heap v.addr 1=some j at hj
    rw [next_at path split] at hj
    obtain ⟨w,hw,eq⟩ := Option.map_eq_some_iff.mp hj
    exact ⟨w,split.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_mem_head? hw)),eq⟩

theorem SourceAddr.names {i} (h : SourceAddr xs i) (path : Thread heap root xs)
    (ord : sortedCells xs) (valid : i.bind (payloadAt heap)=some p) :
    NamesAt xs p (atAddr heap i) := by
  cases i with
  | none => cases valid
  | some a =>
    obtain ⟨v,m,rfl⟩ := h _ rfl
    have val := payload_at (Chain.hasPayload path.cells m)
    change payloadAt heap v.addr=some p at valid
    obtain rfl := Option.some.inj (valid.symm.trans val)
    intro u w edge col
    obtain ⟨l,r,split,rfl⟩ := edge
    have sorted := ord
    rw [split] at sorted m
    obtain ⟨_,tail,before⟩ := List.pairwise_append.mp sorted
    rcases List.mem_append.mp m with early|m
    · exact ((before _ early _ List.mem_cons_self).not_ge col.1).elim
    cases r with
    | nil =>
      change v.point.1∈Ico u.point.1 u.point.1 at col
      exact (col.2.not_ge col.1).elim
    | cons w ws =>
      change v.point.1∈Ico u.point.1 w.point.1 at col
      rcases List.mem_cons.mp m with rfl|m
      · simp [atAddr,next_at path split,namesOf,Sweep.tip]
      rcases List.mem_cons.mp m with rfl|m
      · exact (lt_irrefl _ col.2).elim
      exact (col.2.asymm ((List.pairwise_cons.mp (List.pairwise_cons.mp tail).2).1 _ m)).elim

theorem Band.addresses (cut : Band xs pre mid post T g) (path : Thread heap root xs)
    (ord : sortedCells xs) (lower : NamesAt xs (facePoint g.cut g.lo) (get (facePoint g.cut g.lo)))
    (upper : NamesAt xs (facePoint g.cut g.hi) (get (facePoint g.cut g.hi))) :
    SourceAddr xs (anchor heap root get true (facePoint g.cut g.lo)) ∧
    SourceAddr xs (anchor heap root get false (facePoint g.cut g.hi)) := by
  have split := cut.split
  have nz := cut.nonempty
  have address {q : Option ℕ} {v : Cell} (eq : q=some v.addr) (m : v∈mid) : SourceAddr xs q := by
    intro i hi
    exact ⟨v,split.symm ▸ List.mem_append_left _ (List.mem_append_right _ m),Option.some.inj (eq.symm.trans hi)⟩
  constructor
  · cases mid with
    | nil => exact (nz rfl).elim
    | cons z rest =>
      have whole : xs=pre++z::(rest++post) := by simpa using split
      exact address (first_at path ord lower whole cut.left (cut.center z List.mem_cons_self).1 cut.reach)
        List.mem_cons_self
  obtain ⟨z,eq⟩ : ∃z,mid.getLast?=some z := ⟨_,List.getLast?_eq_some_getLast nz⟩
  have mz := List.mem_of_getLast? eq
  obtain ⟨ys,shape⟩ := List.getLast?_eq_some_iff.mp eq
  have whole : xs=(pre++ys)++z::post := by rw [split,shape];simp
  exact address (last_before path ord upper whole (cut.center z mz).2 cut.right) mz

end ClipAccess

end DCH.Merger.Physical.PaperReplace
