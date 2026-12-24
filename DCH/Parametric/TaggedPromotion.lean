module

public import DCH.Parametric.CarryRows
public import DCH.Parametric.SymbolicJournal
import Mathlib.Tactic

/-! Reconstruct the complete immutable row stream and chunk reports of
a multiway physical promotion using only the retired block streams. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.RecordCatalog
open Kinetic ChainTree IntervalTree Maintenance Sentinels.Symbolic.RecordKeys Cslib.Algorithms.Lean
open scoped Classical

def grouped (tables : Table) (css : List (List Piece)) := css.map (fun cs => cs.flatMap (fun c => (tables c.name).rows))

theorem grouped_of {tag b css} (ok : ∀ cs∈css,Valid tag b cs) :
    grouped b css=(css.map (fun cs => cs.flatMap Piece.points)).map (List.map (Row.ofPoint tag)) := by
  unfold grouped;rw [List.map_map];apply List.map_congr_left;intro cs mc
  change cs.flatMap (fun c => (b c.name).rows)=(cs.flatMap Piece.points).map (Row.ofPoint tag)
  rw [List.map_flatMap]
  unfold List.flatMap
  apply congrArg List.flatten
  exact List.map_congr_left (fun c m => by rw [ok cs mc c m];rfl)

def partition : List Piece→List Row→List (ℕ×Bundle)
  | [],_ => []
  | c::cs,rs => (c.name,bundle (rs.take c.points.length))::partition cs (rs.drop c.points.length)

theorem partition_of (tag : Point→ℕ) (cs : List Piece) (tail : List Row) :
    partition cs (((cs.flatMap Piece.points).map (Row.ofPoint tag))++tail)=cs.map (fun c => (c.name,bundleOf tag c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.map_append,List.append_assoc,partition,List.map_cons]
    let y := c.points.map (Row.ofPoint tag)
    rw [←show y.length=c.points.length from List.length_map ..]
    rw [List.take_left' (by rfl)]
    change (c.name,bundle y)::partition cs ((y++((cs.flatMap Piece.points).map (Row.ofPoint tag)++tail)).drop y.length)=_
    rw [List.drop_left,ih];rfl

theorem birth_member {σ ops rep φ C} {hs : Merger.Spec (σ:=σ) ops rep φ C} {b : Birth rep}
    (proper : b.Valid hs) {p : Point} (m : p∈b.chain) : p∈b.retired.flatten := by
  obtain ⟨_,_,ret,chain,all_⟩ := proper
  have vis : p∈UpperChain b.output.lines := chain ▸ m
  have mem : p∈b.output.lines := upperVertices_subset _ (mem_upperChain.mp vis)
  rw [all_,Finset.mem_biUnion] at mem
  obtain ⟨S,sel,pt⟩ := mem
  have sub : S⊆b.output.lines := by rw [all_];exact fun q mq => Finset.mem_biUnion.mpr ⟨S,sel,mq⟩
  have child := JoinDelete.visible_in_child sub pt (mem_vertexFinset.mpr (mem_upperChain.mp vis))
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp sel)
  rw [ret,List.mem_flatten]
  exact ⟨_,List.mem_map_of_mem mk,mem_upperChain.mpr (mem_vertexFinset.mp child)⟩

def publishRows (tables : Table) (z : Promotion) (newChain : List Point) : TimeM ℕ (List (ℕ×Bundle)×Sentinels.Symbolic.RecordKeys.Call) :=
  let input := grouped tables z.old
  let all_ := matchChain input newChain
  let add := partition z.issued.born all_.ret
  let gone := input.flatMap (List.map Row.ticket)
  let outs := Sentinels.Symbolic.RecordKeys.describe none none (add.map (fun x => x.2.rows))
  ⟨(add,.publish gone outs.ret),all_.time+outs.time+9*(input.flatten.length+all_.ret.length+z.issued.born.length+input.length)+5⟩

theorem report_pts (tag : Point→ℕ) (pcs : List Piece) :
    (pcs.map (fun c => (c.name,bundleOf tag c))).map (fun x => x.2.rows)=(pcs.map Piece.points).map (List.map (Row.ofPoint tag)) := by
  simp [bundleOf,bundle,Function.comp_def]

theorem promote {σ ops rep φ C h} {hs : Merger.Spec (σ:=σ) ops rep φ C} {b : Birth rep} {z : Promotion}
    (proper : b.Valid hs) (mat : Matched h z b) (tag : Point→ℕ) (tab : Table)
    (ok : ∀ cs∈z.old,Valid tag tab cs) :
    let got := publishRows tab z b.chain
    got.ret.1=z.issued.born.map (fun c => (c.name,bundleOf tag c)) ∧
      got.ret.2=Sentinels.Symbolic.RecordKeys.Call.named tag (z.symbolic tag) ∧
      got.time≤(Nat.clog 2 z.old.length+1)*(4*b.retired.flatten.length+z.old.length+3)+
        (Sentinels.Symbolic.describe none none (z.issued.born.map Piece.points)).time+
          9*(b.retired.flatten.length+b.chain.length+z.issued.born.length+z.old.length)+5 := by
  let input := grouped tab z.old
  have enc : input=b.retired.map (List.map (Row.ofPoint tag)) := (grouped_of ok).trans (congrArg _ mat.2.1)
  have flat : input.flatten=b.retired.flatten.map (Row.ofPoint tag) := by rw [enc,List.map_flatten]
  have order (xs) (m : xs∈input) : Sorted xs := by
    rw [enc,proper.2.2.1] at m
    obtain ⟨_,mk,rfl⟩ := List.mem_map.mp m
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mk
    apply List.pairwise_map.mpr
    exact (upperChain_increasing k.lines).imp (fun h => decide_eq_true (le_of_lt h))
  have chain := proper.2.2.2.1
  have okrow : ∀ r∈input.flatten,r=Row.ofPoint tag r.point := by rw [flat];rintro r m;obtain ⟨p,_,rfl⟩ := List.mem_map.mp m;rfl
  have haveAll (p) (m : p∈b.chain) : Row.ofPoint tag p∈input.flatten := by rw [flat];exact List.mem_map_of_mem (birth_member proper m)
  obtain ⟨found,work⟩ := match_ok tag input b.chain order (chain ▸ upperChain_increasing _) haveAll okrow
  have points : z.issued.born.flatMap Piece.points=b.chain := by rw [mat.2.2.2.1,chain];exact mat.2.2.1.1
  have parts : partition z.issued.born (matchChain input b.chain).ret=z.issued.born.map (fun c => (c.name,bundleOf tag c)) := by
    rw [found,←points];simpa only [List.append_nil] using partition_of tag z.issued.born []
  have gone : input.flatMap (List.map Row.ticket)=retiredHandles tag z := by
    rw [show input.flatMap (List.map Row.ticket)=input.flatten.map Row.ticket from (List.map_flatten ..).symm.trans (by rfl),flat,List.map_map,←mat.2.1]
    simp [retiredHandles,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def,Row.ofPoint]
  have out := describe_named tag none none (z.issued.born.map Piece.points)
  change Sentinels.Symbolic.RecordKeys.describe none none _=_ at out
  have len : input.length=z.old.length := List.length_map ..
  have n := congrArg List.length flat
  simp only [List.length_map] at n
  rw [n,len] at work
  rw [found] at parts
  simp only [publishRows,show grouped tab z.old=input from rfl,parts,report_pts,out,gone,found,n,len,List.length_map]
  exact ⟨trivial,rfl,by omega⟩

end DCH.Parametric.Outer.Catalog.RecordCatalog
