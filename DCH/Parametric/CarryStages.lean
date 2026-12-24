module

public import DCH.Parametric.StageExchange
public import DCH.Parametric.StageQuery
import Mathlib.Tactic

/-! The exact intermediate catalog states of a carry. At a join the
processing loop consumes the named old trees and issues the new tree;
all other catalog slots persist without edits. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

theorem merged_separate {h} (old frame : List (View h)) (fresh : View h) (sep : separate (old++frame))
    (same : fresh.lines=covered old) : separate (fresh::frame) := by
  obtain ⟨_,outside,cross⟩ := List.pairwise_append.mp sep
  refine List.pairwise_cons.mpr ⟨?_,outside⟩
  intro a ma; apply Finset.disjoint_left.mpr; intro p inNew inA
  obtain ⟨v,mv,pv⟩ := mem_covered.mp (same ▸ inNew)
  exact Finset.disjoint_left.mp (cross v mv a ma) pv inA

theorem merged_covered {h} (old frame : List (View h)) (fresh : View h) (same : fresh.lines=covered old) :
    covered (fresh::frame)=covered (old++frame) := by
  ext p
  simp [mem_covered,List.mem_cons,List.mem_append,same,or_and_right,exists_or]

theorem merged_admits {h point tag pool} (old frame : List (View h)) (fresh : View h)
    (ad : Admits point tag pool (old++frame)) (same : fresh.lines=covered old) : Admits point tag pool (fresh::frame) := by
  intro a ma p mp; rcases List.mem_cons.mp ma with rfl|hr
  · obtain ⟨v,mv,pv⟩ := mem_covered.mp (same ▸ mp)
    exact ad v (List.mem_append_left _ mv) p pv
  · exact ad a (List.mem_append_right _ hr) p mp

theorem view_tickets {h} (tag : Point→ℕ) (vs : List (View h)) :
    vs.flatMap (fun v => (sequence v.tree).flatMap (fun c => c.points.map tag))=reportHandles tag (payloads vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,show payloads (v::vs)=v.payloads++payloads vs from rfl,handles_append,ih,View.payloads,handles_reports]

inductive CarryStages {σ : Type} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {h : ℕ} :
    List (View h) → List (Birth rep) → List Promotion → List (View h) → Prop where
  | stop (vs) : CarryStages vs [] [] vs
  | join {birth : Birth rep} {z : Promotion} {births zs final} (old frame : List (View h)) (fresh : View h) (live : old≠[])
      (same : fresh.lines=covered old) (selected : birth.moving=family old)
      (output : birth.output.lines=fresh.lines) (rank : z.rank=birth.rank)
      (previous : z.old=old.map (fun v => ChainTree.sequence v.tree))
      (issued : z.issued.born=ChainTree.sequence fresh.tree) (tail : CarryStages (fresh::frame) births zs final) :
      CarryStages (old++frame) (birth::births) (z::zs) final

theorem gather_stages {σ ops rep φ C dep h} (hs : Merger.Spec (σ := σ) ops rep φ C)
    (g : ℕ) (pos : 0<h) (c : Cache Tree dep) (k : Cache (Block rep) dep) (correct : ∀ i, Represents (c.get i) (k.get i).lines h)
    (base level : ℕ) (seed : Tree) (x : Block rep) (valid : Represents seed x.lines h) (bs : Buckets (Route dep))
    (sep : separate (⟨x.lines,seed,valid⟩::bs.flatten.map (fun i => (⟨(k.get i).lines,c.get i,correct i⟩ : View h)))) :
    let P := BlockState.primary hs
    let data := rankData k.get bs
    let pub := publish h c base seed bs (journal hs g level x data).steps
    let dest := (carry P g x data).entry
    let p := plan g bs
    ∃ good : Represents pub.tree dest.lines h,
      CarryStages (⟨x.lines,seed,valid⟩::bs.flatten.map (fun i => (⟨(k.get i).lines,c.get i,correct i⟩ : View h))) (journal hs g level x data).steps pub.changes
        (⟨dest.lines,pub.tree,good⟩::(p.first++p.tail.flatten).map (fun i => (⟨(k.get i).lines,c.get i,correct i⟩ : View h))) := by
  let P := BlockState.primary hs
  let row (i : Route dep) : View h := ⟨(k.get i).lines,c.get i,correct i⟩
  induction bs generalizing x base level seed with
  | nil => exact ⟨valid,.stop _⟩
  | cons q qs ih =>
    by_cases stop : q.length+1<g
    · simp only [rankData,journal,carry,plan,List.map_cons,List.length_map,stop,ite_true,publish,List.flatten_cons]
      exact ⟨valid,.stop _⟩
    · let r : View h := ⟨x.lines,seed,valid⟩
      let src := x::q.map k.get
      let rows := r::q.map row
      let rest := qs.flatten.map row
      let next := (group P src).ret
      let made := build base h (envelopeStream next).ret
      have done := build_ok base h next.lines pos (envelopeStream next).ret (envelope_ok next).1
      let formed : View h := ⟨next.lines,made.ret.tree,done.1⟩
      have allSep : separate (rows++rest) := by simpa only [rows,rest,r,row,List.flatten_cons,List.map_append,List.cons_append] using sep
      have source := (List.pairwise_append.mp allSep).1
      have apart : Apart P src := by
        change List.Pairwise (fun a b : Block rep => Disjoint a.lines b.lines) (x::q.map k.get)
        change List.Pairwise (fun a b : View h => Disjoint a.lines b.lines) (r::q.map row) at source
        simpa only [List.pairwise_cons,List.pairwise_map,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,r,row] using source
      have same : formed.lines=covered rows := by
        change P.lines (group P src).ret=_
        rw [group_union P src apart]
        ext p; simp [mem_blockUnion,mem_covered,src,rows,r,row,P,BlockState.primary]
      have postSep := merged_separate rows rest formed allSep same
      let z : Promotion := ⟨level+1,(collect (seed::q.map c.get)).ret,made.ret⟩
      have old : z.old=rows.map (fun v : View h => sequence v.tree) := by
        change (collect (seed::q.map c.get)).ret=_
        rw [(collect_ok _).1]; simp [rows,r,row,List.map_map,Function.comp_def]
      obtain ⟨v,advanced⟩ := ih made.ret.next (level+1) made.ret.tree next done.1 postSep
      let birth : Birth rep := ⟨level+1,src,(streams src).ret,next,(envelopeStream next).ret⟩
      have selected : birth.moving=family rows := by simp [birth,src,rows,r,row,Birth.moving,Birth.selected,family,List.map_map,Function.comp_def]
      have stage := CarryStages.join (birth:=birth) (z:=z) rows rest formed (by simp [rows]) same selected rfl rfl old done.2.1.symm advanced
      simp only [rankData,journal,carry,plan,List.map_cons,List.length_map,stop,ite_false,publish]
      exact ⟨v,by simpa only [List.flatten_cons,List.map_append,List.cons_append,rows,rest,row,r,birth,z,made,next,P,src,rankData] using stage⟩

end DCH.Parametric.Outer.Catalog
