module
public import DCH.Unified.Merger.PhysMergerFinal.Border.UntouchedRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


open Historical Exchange
variable {V : Finset Point} {view : SpliceView} {left right : Point}
  {oldP oldQ : SiteEnd S V H} {ss : List SiteData}
local notation "Prior" => SiteEnd S V H


open GuardIndex ArchiveWindow
variable {oldA oldB : SiteEnd S V H} {all : Historical.Sites tab oldA oldB}
  {part : all.Local oldP oldQ}
  {R : Finset Shortcut} {oldTab : CandidateTable V}
  {prior : Opposite (K:=R) oldTab all.bands}
  {sites : Historical.Sites tab p q} {written : ℕ}
  {prefix_ middle suffix_ : List SiteData}


open Historical.ReverseWing
variable {a b : SiteEnd V S R} {i j : SiteEnd T S R} {dir : Bool}
  {rows : CandidateTable T}
local notation "away" => ReverseWing.Before (l:=left) (r:=right) (d:=dir)
local notation "Ar" => HeldSegment S R oldTab
local notation "Br" => HeldSegment S R rows

variable {pre post mid was : List (HeldSegment S R oldTab)}
  {head tail core whole : List (HeldSegment S R rows)}

theorem old_blocks (part : all.Local oldP oldQ) (prior : Opposite (K:=R) oldTab all.bands) :
    ∃ (a : Opposite (K:=R) oldTab part.before.bands)
      (b : Opposite (K:=R) oldTab part.live.bands)
      (c : Opposite (K:=R) oldTab part.after.bands),
      prior.blocks = a.blocks ++ (b.blocks ++ c.blocks) := by
  have shape := congrArg Historical.Sites.bands part.same
  rw [Historical.Sites.append_bands,Historical.Sites.append_bands] at shape
  obtain ⟨pre,rest,eq⟩ := (shape ▸ prior).split_exact
  obtain ⟨live,post,rfl⟩ := rest.split_exact
  refine ⟨pre,live,post,?_⟩
  have cols := Opposite.blocks_cast shape.symm prior
  rw [eq,Opposite.append_blocks,Opposite.append_blocks] at cols
  exact cols.symm

theorem strip_lengths {α : Type*} {f g h x y z : List α}
    (eq : f ++ (g ++ h) = x ++ (y ++ z)) (len : f.length = x.length)
    (n : h.length = z.length) : f = x ∧ g = y ∧ h = z := by
  have pair := List.append_inj eq len
  have span := congrArg List.length pair.2
  rw [List.length_append,List.length_append] at span
  exact ⟨pair.1,List.append_inj pair.2 (by omega)⟩

theorem far_detached (fr : FringeInput part prior view left right T)
    (w : Expanded part) (low : w.low.point.1 < left.1) (high : right.1 < w.high.point.1)
    (reached : w.Reached left right)
    (eq : prior.blocks = pre ++ (mid ++ post))
    (i : part.before.spans = pre.length + (inward view false oldP.point).toNat)
    (j : part.after.spans = (inward view true oldQ.point).toNat + post.length) :
    Off left right false pre ∧ Off left right true post := by
  obtain ⟨a,b,c,cut⟩ := old_blocks w.localPart prior
  have pair := w.positions a c fr.left fr.right low high reached.1 reached.2
  have one : pre.length = a.blocks.length := Nat.add_right_cancel (i.symm.trans pair.1)
  have two : post.length = c.blocks.length := Nat.add_left_cancel (j.symm.trans pair.2)
  obtain ⟨rfl,_,rfl⟩ := strip_lengths (cut.symm.trans eq) one.symm two.symm
  exact ⟨edges_off w.front _ (w.front.order.trans_lt low) low,
    edges_off w.back _ high (high.trans_le w.back.order)⟩

theorem ranked_wings (fr : FringeInput part prior view left right T)
    (w : Expanded part) (low : w.low.point.1 < left.1) (high : right.1 < w.high.point.1)
    (reached : w.Reached left right)
    (ranked : Ranked view oldP.point oldQ.point prior.blocks core whole
      part.before.spans part.after.spans) :
    ∃ pre post, Detached view oldP.point oldQ.point prior.blocks pre post ∧
      Historical.Published pre post core whole ∧ Off left right false pre ∧ Off left right true post := by
  obtain ⟨pre,post,det,pub,i,j⟩ := ranked
  obtain ⟨ms,eq,keys⟩ := det
  exact ⟨pre,post,⟨ms,eq,keys⟩,pub,far_detached fr w low high reached eq i j⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
