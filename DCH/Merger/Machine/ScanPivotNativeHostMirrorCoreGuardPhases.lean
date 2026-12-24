module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardPair
public import DCH.Merger.Machine.ScanPivotBudget
import Mathlib.Tactic

/-! Use the actual returned working interval to run both phases. The first phase records the splitter tape, and the second consumes the updated columns. Both are paid by the same patch budget. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
variable {name : Point → ℕ} {stop head_ : ℕ}

open PaperReplace PaperReplace.Direct
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {ρ : ℕ → ℕ} {key : Point → ℕ}
local notation "src_" => (c.outer.pad I)
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "ref_" => (address c v₀ I)
local notation "link_" => (ρ ∘ address c v₀ I)
local notation "before_" => (c.outer.inner.left)
local notation "after_" => (c.outer.inner.right)

variable {endA endB prev cur : Word}

namespace Zip
variable {f : File}

local notation "end_" => (rimStop c d)
local notation "rim_" => (rimSide c d)
local notation "peer_" => (ρ ∘ peer c v₀ d)
local notation "base_" => (ρ ∘ source c v₀ d)
local notation "shell_" => (shell w.heap d loc)
local notation "file_" => (File.mk shell_ peer_ base_ loc link_)

local notation "codeNext_" => (out.state.core.raw.store.source.heap)
local notation "next_" => (address c out.state (I.replace d p L))
local notation "oldLink_" => (ρ ∘ address c v₀ I)
local notation "newLink_" => (ρ ∘ address c out.state (I.replace d p L))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

variable {raw : CallResult (Bordered.State c.inner)}
local notation "raw_" => Operations.replace (Bordered.ops c.inner) v₀.core.raw d (ref_ p) (L.map (c.code.cell ∅ d))

variable {P₀ : Routine 10 9} {K work peak : ℕ} {m₀ : Local}

namespace Mirror
open HeapFrame (Names)
variable {φ : Names}

open BridgeCode.Capture
variable {chains : Bool → List Cell} {room : Point → Bool → ℕ} {slots : Bool → Point → Bool → Option ℕ}
variable {W : SourceImage I} {entry after : Mem}

local notation "hidden_" => (v₀.core.raw.store.source)
local notation "tip_" => (c.code.top (c.outer.pad I) ∅ p)
local notation "data_" => (L.map (c.code.cell ∅ d))
local notation "bound_" => (φ (address c v₀ I p))

variable {α : Fin 185 → Word} {β : Fin 3 → Word} {P₁ : Routine 192 9}

local notation "al_" => (W.A.map (cell φ))
local notation "br_" => (W.B.map (cell φ))
local notation "home_" => (φ W.root)
local notation "lh_" => (φ W.l)
local notation "rh_" => (φ W.r)
local notation "handles_" => (book φ W)
local notation "inc_" => (incidences φ W.slots)
local notation "pre_" => (roomsAt φ W)

variable {δ : Tie.Dust} {caller : Mem}

namespace Core

open ClippedLookup Overlay ApplyShortcuts SpliceView

local notation "initial_" => List.toFinset (Inputs.side I d)
local notation "fixed_" => List.toFinset (Inputs.side I (!d))
local notation "nextSide_" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)
local notation "occupied_" => (footprint home_ lh_ rh_ al_ br_ handles_)
variable {H : Finset Shortcut} {marks : List MarkedVertex}

variable {manager : Direct.Active I} {deck : Deck manager φ h d}

open Historical GuardIndex ReversePatch
variable {land : Landing deck p L after}
local notation "whole_" => (deck.model.arc.main)
local notation "other_" => (deck.model.arc.rev)
local notation "G_" => (deck.model.G)
local notation "K_" => (deck.model.K)
local notation "prior_" => (SiteEnd fixed_ initial_ G_)
local notation "later_" => (SiteEnd fixed_ nextSide_ G_)

open Reestablish WorkingGuard
variable {index : Directory deck} {searched : Mem} {chosen : Selected index land searched}
local notation "roof_" => (discretize nextSide_ G_)

def Selected.box (run : Selected index land searched) :=
  land.clip.clip.cursor.collect run.i.point.1 run.j.point.1

theorem Selected.taped (run : Selected index land searched)
    (valid : manager.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition (target_).points) (ex : exclusive target_)
    (back : ColumnArray (UpperChain nextSide_)) (tab : CandidateTable nextSide_)
    (csp : ℕ) (large : 125≤csp) :
    ∃(arr : ColumnArray (UpperChain roof_)) (limit : ℕ),
      CursorResult run.box arr run.i.point.1 run.j.point.1 ∧
      Nonempty (FringeInput run.part other_ land.post.view land.left land.right nextSide_) ∧
      run.part.Taped land.post.view other_ arr (land.post.valid.packetArray back) tab land.left land.right csp limit ∧
      entryWork run.box L.length+limit≤(whole_).energy+(other_).energy+
        7*(∑z∈fixed_,(phase fixed_ initial_ (whole_).selected z).credit csp)+
        (∑z∈initial_,(phase initial_ fixed_ ((other_).selections.image PointCertificate.origin) z).credit csp)+
        phaseFee csp L.length := by
  have ok := (deck.chosen.correct valid).1
  have oldGP := ok.ready.geometry.gp
  have oldDis := ok.ready.geometry.dis
  have rep := deck.store.rep
  let clip := land.clip
  have br := land.bounds
  have edit := land.post.valid
  have idx := deck.valid.rep.spacing
  obtain ⟨newGP,newDis⟩ := input_geometry target_ d gp ex
  rw [fixedSide] at newGP newDis
  have cuts (g) (m : g∈G_) := (rep.localCut g m).shrink (Set.Subset.rfl : upperClosure fixed_⊆_) legal.shrinking
  have model := RoofSite.on_domains newGP newDis cuts br.domain
  have streaks := (whole_).reverse_marks other_ idx.crossings
  obtain ⟨arr,sort,limit,size,good,vertical,repair,cost⟩ :=
    run.part.aligned_run edit br.left br.right run.left run.right oldGP oldDis newGP newDis rep.localCut
      legal.shrinking clip.clip.owners clip.clip.correct rep.separate (whole_).apart idx.forward br.domain
      clip.clip.cursor back tab csp large idx.reverseCuts (fields (other_).selections (other_).crossings)
      (other_).selections idx.reverse ((whole_).reverse_apart other_) streaks idx.accounted
  have lo := (owner_before false deck.model.arc.low).trans br.bracket.1
  have hi := br.bracket.2.trans (neg_le_neg_iff.mp (owner_before true deck.model.arc.high))
  have order := (edit.old_left_link br.left).2.2.1.trans (edit.old_right_link br.right).2.2.1
  have dom (x : ℝ) (pos : x∈Set.Icc run.i.point.1 run.j.point.1) :=
    br.domain x ⟨run.part.before.order.trans pos.1,pos.2.trans run.part.after.order⟩
  let fringe : FringeInput run.part other_ land.post.view land.left land.right nextSide_ :=
    ⟨edit,br.left,br.right,⟨lo,order.le.trans hi⟩,⟨lo.trans order.le,hi⟩,run.left,run.right,oldGP,oldDis,
      newGP,newDis,rep.localCut,idx.reverseCuts,legal.shrinking,dom,clip.clip.owners,clip.clip.correct,
      rep.separate,(whole_).apart,idx.forward,(whole_).reverse_apart other_,idx.reverse,streaks,idx.accounted⟩
  have saved := repair.save_patch fringe (by omega) model
  refine ⟨arr,_,⟨sort,size,good,vertical⟩,⟨fringe⟩,saved,?_⟩
  rw [land.post.fresh] at cost ⊢
  change run.box.work+4*run.box.points.length+L.length+limit ≤
    (whole_).energy+156*L.length+10350+3*(∑z∈fixed_,(phase fixed_ initial_ (whole_).selected z).credit csp) at cost
  dsimp only [entryWork,Buffer.materialize,phaseFee]
  rw [Nat.add_mul,Nat.add_mul]
  omega

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
