module

public import DCH.Merger.Machine.ReplaceStartWrite

/-! Publish the site directory with the native stamp loop. Its
initial register is the saved head from the emitter. The linked rows
supply both the successor and the owner at each step. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup

open Source
open Source.Layout (Crossing)
open Reclaim (Keeps)
namespace Catalog
variable {I : Inputs} {d g : Bool} {h k b : Storage} {i j : ℕ} {ids : List ℕ} {u : Layout}
  {addr : Tagged→ℕ} {cs : List Crossing} {c : Crossing} {q : Point} {dir : ℕ}

variable {rs : List Record} {r : Record} {z : Tagged} {m : Storage}

local notation "base_" => Anchor u I dir addr h
local notation "row_" => ArchiveRow h I u.owned u.room dir addr
local notation "stations_" => ((fun q => u.room q true) '' (I.points : Set Point))

namespace Writer
variable {owner : SiteKey→ℕ} {pub : Point→EndRow} {P : Set ℕ}
    {ds : List Draft} {xs : List SiteRow} {st : Stamps} {t out : Mem}

def prepare (t : Mem) := ((t.put 64 (t.reg 52)).put 65 .nil).put 54 (.scalar 0)

def stampTime (n : ℕ) := (stampNext.cost+2)*n+4

structure Output.StampsReady (h : Storage) (P : Set ℕ) (owner : SiteKey→ℕ) (pub : Point→EndRow)
    (ds : List Draft) (t out : Mem) (xs : List SiteRow) (st : Stamps) : Prop
    extends Output h P owner pub ds t xs st where
  publish : publishSites.Runs (prepare t) out (stampTime ds.length) t.size
  installed : EqualityIndex.Stamped t.heap out.heap st

theorem Output.publish (p : Output h P owner pub ds t xs st)
    (distinct : (ds.map (fun r => owner r.key)).Nodup) :
    ∃out,Output.StampsReady h P owner pub ds t out xs st := by
  have same : t.reg 52=stampHead .nil st := by
    rw [p.top]
    have cells := p.built.cells
    cases xs <;> cases st <;> simp only [List.map_cons,List.map_nil,List.cons.injEq] at cells
    · rfl
    · cases cells
    · cases cells
    · exact congrArg Word.ptr cells.1.symm
  have n := congrArg List.length p.built.owners
  simp only [List.length_map] at n
  obtain ⟨w,code,done,_⟩ := publish_sites (prepare t) .nil st p.built.stamps
    (p.built.owners ▸ distinct) same rfl rfl
  rw [n] at code
  exact ⟨w,p,code,done⟩

theorem marks {ks : List SiteKey} (f : EqualityIndex.Stamped h k st)
    (old : Marks h P pub ks xs) : Marks k P pub ks xs := by
  induction old with
  | nil => exact .nil
  | cons v _ ih =>
    refine .cons ⟨v.sitePrivate,(f.2.2 _ _ (.inr (by decide))).trans v.publicId,?_,?_⟩ ih
    · intro q m
      obtain ⟨off,n,pos,num,den⟩ := v.crossing _ m
      exact ⟨off,n,pos,(f.2.2 _ 0 (.inr (by decide))).trans num,
        (f.2.2 _ 7 (.inr (by decide))).trans den⟩
    · intro q m
      obtain ⟨j,e⟩ := v.next _ m
      exact ⟨j,(f.2.2 _ 1 (.inr (by decide))).trans e⟩

theorem Output.StampsReady.result (p : Output.StampsReady h P owner pub ds t out xs st) :
    EqualityIndex.Stream out.heap xs ∧ Marks out.heap P pub (ds.map Draft.key) xs ∧
      Keys out.heap (ds.map fun r => owner r.key) (xs.map SiteRow.addr) := by
  have old := Segment.append_stream (ys:=[]) p.built.links trivial
  rw [List.append_nil] at old
  have linked := Stamped.keys_on p.installed
  rw [p.built.cells,p.built.owners] at linked
  exact ⟨stream_after_stamps p.installed old,marks p.installed p.built.marks,linked⟩

end Writer

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
