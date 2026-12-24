module

public import DCH.Hull.ChartSlotPublishReturn
import Mathlib.Tactic

/-! An immutable portion of the release list holds the constant cuts. It is outside the pairs touched by primary updates. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}

variable {g : Rows 6} {K : Rows 9} {next : ℕ → ℕ} {s t : Desk}

structure StaticRows (g : Rows 6) (H : Rows 9) (w : Rows 6) (mate : ℕ → ℕ) : Prop where
  holds : Preserves g w
  out : ∀i∈g,Outside H mate i


/-- Both rows of every packed record may be overwritten by a later update. -/
def packedRows (H : Rows 9) (mate : ℕ → ℕ) := H.keys ∪ H.keys.image mate

theorem avoid_packed {i} : i∉packedRows H mate ↔ Outside H mate i := by
  simp [packedRows,Outside,Finset.mem_image,Finmap.mem_keys]

theorem packed_live (packed_ : Packed H w mate) : packedRows H mate ⊆ w.keys := by
  intro i hi
  by_contra absent
  exact (avoid_packed.mpr (packed_.outside absent)) hi

def fixedRows (H : Rows 9) (w : Rows 6) (mate : ℕ → ℕ) :=
  Buckets.PairPage.mask w (packedRows H mate)

theorem StaticRows.fixed (fixed : StaticRows g H w mate) :
    StaticRows g H (fixedRows H w mate) mate := by
  refine ⟨?_,fixed.out⟩
  intro i v rd
  have off := avoid_packed.mpr (fixed.out _ (Finmap.mem_of_lookup_eq_some rd))
  rw [fixedRows,Buckets.PairPage.mask_lookup,ite_eq_right off]
  exact fixed.holds _ _ rd

theorem Paired.tagged_fixed (ok : Paired c H w mate d p) :
    Writer.TaggedBaseOn (packedRows H mate) c w d p := by
  obtain ⟨_,u,i,rd,link,⟨act,v,hit,data⟩,off⟩ := ok
  refine ⟨u,i,rd,link,act,v,?_,data⟩
  rw [Buckets.PairPage.mask_lookup,ite_eq_right (avoid_packed.mpr off),hit]

theorem inbox_fixed {S : Finset Point} {changes : List Native.Change} {ptr : Word}
    (packed_ : Packed H w mate) (cmds : Native.Commands d H ptr changes)
    (loc : ∀q∈S,Paired c H w mate d q)
    (safe : ∀ch∈changes,Writer.Safe S ch ∧ (∀x∈ch.1,Writer.TaggedBase c w d x) ∧
      (∀x∈ch.2,Writer.TaggedBase c w d x)) :
    Writer.InboxOn (packedRows H mate) c w ptr changes := by
  apply Writer.inbox_of (S:=S) packed_ cmds
  intro ch mem
  have valid := (safe _ mem).1
  exact ⟨valid,fun q hq => (loc q (valid.old q hq)).tagged_fixed,
    fun q hq => (loc q (valid.new_ q hq)).tagged_fixed⟩

theorem StaticRows.kept (fixed : StaticRows g H w mate) (ext : Spared H w mate K z next) :
    StaticRows g K z next := by
  constructor
  · intro i u rd
    have old := fixed.holds _ _ rd
    exact (ext.spare i (Finmap.mem_of_lookup_eq_some old)
      (fixed.out _ (Finmap.mem_of_lookup_eq_some rd))).1.trans old
  · intro i hi
    obtain ⟨u,rd⟩ := Finmap.mem_iff.mp hi
    exact (ext.spare i (Finmap.mem_of_lookup_eq_some (fixed.holds _ _ rd)) (fixed.out _ hi)).2

theorem Spared.more (ok : Spared H w mate K z next) (ext : Preserves z k) :
    Spared H w mate K k next := by
  constructor
  intro i hi out
  obtain ⟨eq,off⟩ := ok.spare _ hi out
  obtain ⟨u,rd⟩ := Finmap.mem_iff.mp hi
  exact ⟨(ext i u (eq.trans rd)).trans rd.symm,off⟩

theorem Bookends.reuse (ok : Bookends c g fb s) (fixed : StaticRows g H w mate)
    (top : t.reg 35=s.reg 35) (bottom : t.reg 36=s.reg 36) : Bookends c w fb t :=
  ⟨top.symm ▸ ok.top.more fixed.holds,bottom.symm ▸ ok.bottom.more fixed.holds⟩

theorem Bookends.change (ok : Bookends c g fb s) {c' : Config}
    (top : t.reg 35=s.reg 35) (bottom : t.reg 36=s.reg 36) : Bookends c' g fb t := by
  obtain ⟨⟨a,aa,hi,_⟩,⟨b,bb,lo,_⟩⟩ := ok
  exact ⟨⟨a,top.trans aa,hi,fun _ h => by cases h⟩,
    ⟨b,bottom.trans bb,lo,fun _ h => by cases h⟩⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
