module

public import DCH.IntervalTree.LocalTransition
public import DCH.Parametric.ChunkCarries
import Mathlib.Tactic

/-! Consume a promotion emitted by the primary rank carry. Retirement
uses the lists of named pieces returned by the participating slots.
Birth uses the output block's newly built named catalog. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Outer Outer.Catalog Cslib.Algorithms.Lean Kinetic ChainTree Set
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

def retiredHandles (tag : Point→ℕ) (z : Promotion) := z.old.flatMap (fun cs => cs.flatMap (fun c => c.points.map tag))

def promotion (g : ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable H) (z : Promotion) : TimeM ℕ (Mutable H) :=
  let old := retiredHandles tag z
  let new_ := describe none none (z.issued.born.map Piece.points)
  let out := transact hp point tag g s old new_.ret
  ⟨out.ret,out.time+new_.time+2*old.length+2*z.old.length+4⟩

def fromBlocks {σ rep} (h : ℕ) (part : ∀ B, Maintained.Partition B h) (bs : List (Block (σ:=σ) rep)) :=
  bs.flatMap (fun b => (describe none none (part b.lines).chunks).ret)

theorem fromBlocks_ids {σ rep} (h : ℕ) (part : ∀ B, Maintained.Partition B h) (tag : Point→ℕ) (bs : List (Block (σ:=σ) rep)) :
    reportHandles tag (fromBlocks h part bs)=((bs.map (fun b => UpperChain b.lines)).flatten.map tag) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change reportHandles tag (_++fromBlocks h part bs)=_
    rw [handles_append,block_handles,ih]; simp

theorem Stage.promotion {g hp point tag s pool σ ops rep φ C} (hg : 2≤g) (hs : Merger.Spec (σ:=σ) ops rep φ C)
    (h : ℕ) (part : ∀ B, Maintained.Partition B h) (frame : List Payload) (birth : Birth rep) (z : Promotion)
    (source : birth.Valid hs) (aligned : Matched h z birth)
    (w : Stage (H:=H) (D:=D) g hp point tag s pool (frame++fromBlocks h part birth.inputs))
    (inj : Set.InjOn point pool) (tickets : ∀ p ∈ birth.output.lines,point (tag p)=p ∧ tag p ∈ pool)
    (frameUnique : (reportHandles tag frame).Nodup) (other : ∀ i ∈ reportHandles tag frame, i ∉ birth.output.lines.image tag) :
    Stage g hp point tag (Maintenance.promotion g hp point tag s z).ret pool
      (frame++reports none none (sequence z.issued.tree)) := by
  let old := fromBlocks h part birth.inputs
  let born := reports none none (sequence z.issued.tree)
  let S := birth.output.lines
  have ⟨_,apart,retired,_,combined⟩ := source
  have ⟨_,named,formed,issued,_⟩ := aligned
  let partN : Maintained.Partition S h := ⟨_,formed.1,formed.2⟩
  have before := fromBlocks_ids h part tag birth.inputs
  have after_ : reportHandles tag born=(UpperChain S).map tag := block_handles partN tag
  have subset (k) (hk : k ∈ birth.inputs) : k.lines⊆S := by
    intro p m; change p ∈ birth.output.lines; rw [combined]
    exact Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hk),m⟩
  let coords := (birth.inputs.map (fun b => UpperChain b.lines)).flatten
  have inner (a) (ha : a ∈ coords) : a ∈ S := by
    obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact subset b hb (upperVertices_subset _ (mem_upperChain.mp mem))
  have original : coords.Nodup := by
    rw [show coords=birth.inputs.flatMap (fun b => UpperChain b.lines) from (List.flatMap_def ..).symm]
    apply List.nodup_flatMap.mpr
    exact ⟨fun b _ => (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e)),
      apart.imp (fun sep a left right => Finset.disjoint_left.mp sep (upperVertices_subset _ (mem_upperChain.mp left)) (upperVertices_subset _ (mem_upperChain.mp right)))⟩
  have addFrame (xs : List Point) (ys : List Payload) (ids : reportHandles tag ys=xs.map tag) (nd : xs.Nodup)
      (inS : ∀ p ∈ xs, p ∈ S) : (reportHandles tag (frame++ys)).Nodup := by
    rw [handles_append,ids]; apply List.nodup_append'.mpr
    exact ⟨frameUnique,nd.map_on (fun a ma b mb eq => (tickets _ (inS _ ma)).1.symm.trans ((congrArg point eq).trans (tickets _ (inS _ mb)).1)),
      fun i mi hit => by obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit; exact other _ mi (Finset.mem_image_of_mem _ (inS _ hp))⟩
  have live (i) (hi : i ∈ reportHandles tag old) : i ∈ pool := by
    rw [show reportHandles tag old=coords.map tag from before] at hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi; exact (tickets _ (inner _ hp)).2
  have allow (r) (hr : r ∈ born) (a : Arc) (ha : a ∈ r.arcs) : tag a.point ∈ pool := by
    have all : tag a.point ∈ reportHandles tag born := mem_reportHandles.mpr ⟨_,r,hr,a,ha,rfl,rfl⟩
    rw [after_] at all
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp all; exact eq ▸ (tickets _ (upperVertices_subset _ (mem_upperChain.mp hp))).2
  have geo := describe_ok [] [] partN.chunks S (by simpa using partN.sequence.symm) (fun c hc => List.ne_nil_of_length_pos (partN.packed c hc).1)
  have done := Stage.replace hg frame old born w inj (addFrame coords old before original inner)
    (addFrame (UpperChain S) born after_ ((upperChain_increasing S).imp (fun lt e => lt.ne (congrArg Prod.fst e))) (fun p hp => upperVertices_subset _ (mem_upperChain.mp hp)))
    live allow (fun r hr => ⟨S,geo.2.1 r hr⟩)
  have align : retiredHandles tag z=reportHandles tag old := by
    rw [show reportHandles tag old=coords.map tag from before]
    change retiredHandles tag z=(birth.inputs.map (fun b => UpperChain b.lines)).flatten.map tag
    rw [←retired,←named]; simp [retiredHandles,List.map_flatten,Function.comp_def,List.flatMap_def]
  change Stage g hp point tag (transact hp point tag g s (retiredHandles tag z) (reports none none z.issued.born)).ret pool (frame++born)
  rw [align,issued]; exact done

end DCH.IntervalTree.Maintenance
