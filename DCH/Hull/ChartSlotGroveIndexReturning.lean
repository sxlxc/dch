module

public import DCH.Hull.ChartSlotGroveIndexCaches
import Mathlib.Tactic

/-! Preserve the private source anchors while the second Replace runs, including frames for the retained old locators. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

theorem returning (old : Dormant v s.heap w) (low : Lower v s t skipped loc)
    (heap : b.heap=t.heap) (high : Upper v b u name)
    (first : Piece d t.heap report_ (t.reg 0) X loc)
    (last : Piece d u.heap report_ (u.reg 0) Y name)
    (prior : Backing v a loc A B) (update : Scanned a.heap t.heap Z) :
    ∃P Q U V,Caches v s.heap u.heap X Y A B P Q U V loc name := by
  obtain ⟨P,Q,left,offL⟩ := occupied low old.lower_ready first.front first.chain
  obtain ⟨U,V,right,offR⟩ := occupied high (upper_ready old low) last.front last.chain
  rw [v.lower.2.1] at left offL
  rw [(extractor v.hit).2.1] at right offR
  have stamps := stamped prior update left
  have outside {i} (hi : bottomRows v P Q loc i) : i∉(upperRows).rows := by
    intro mem
    have live := pending_live old (v.pair.private_ (List.mem_append_right _ mem))
    exact v.pair.fork.cacheSeparate ((offL _ hi).2 live) mem
  have current {i} (hi : bottomRows v P Q loc i) : i∈b.heap.keys :=
    heap.symm ▸ cache_live left hi
  have unchanged (i) (hi : bottomRows v P Q loc i) (f) :
      Wire.word u.heap i f=Wire.word t.heap i f := by
    rw [Wire.word,FingerTree.Code.read,high.frame _ (current hi) (outside hi),heap]
    rfl
  have keep (i) (hi : bottomRows v P Q loc i ∨ topRows v U V name i)
      (live : i∈s.heap.keys) : i∈sleeping v := by
    by_cases hit : i∈(lowerRows).rows
    · exact List.mem_append_left _ hit
    rcases hi with own|own
    · exact False.elim (hit ((offL _ own).2 live))
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp live
    have mem := Finmap.mem_of_lookup_eq_some ((low.frame _ live hit).trans rd)
    exact List.mem_append_right _ ((offR _ own).2 (heap.symm ▸ mem))
  refine ⟨P,Q,U,V,stored_copy left unchanged (fun _ ok => high.coords _ (heap.symm ▸ ok)),
    anchors_copy stamps (fun _ hi => unchanged _ (.inr (.inl hi)) _),
    right,keep,?_,fun i hi mem => outside hi ((offR i mem).2 (current hi))⟩
  intro i hi
  refine ⟨fun hit => (shield_prior old hit).2 (keep _ hi (shield_prior old hit).1),?_⟩
  rw [List.map_append,List.mem_append,not_or]
  rcases hi with own|own
  · exact ⟨(offL _ own).1,fun hit => (high.owned Y last.front last.chain _ hit).elim
      (fun h => h (current own)) (outside own)⟩
  · exact ⟨fun hit => lower_disjoint old low first hit
      ((offR _ own).2 (heap.symm ▸ first.chain.live _ hit)),(offR _ own).1⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
