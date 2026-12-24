module

public import DCH.Parametric.StageExchange

/-! Thread the mutable endpoint index through every intermediate block
of a carry. The retired lists and new partitions are the ones emitted
by the actual publication algorithm. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

theorem gather_stage {σ ops rep φ C dep h V E} (hs : Merger.Spec (σ := σ) ops rep φ C)
    (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (pool : Finset ℕ) (inj : Set.InjOn point pool)
    (g : ℕ) (hg : 2≤g) (pos : 0<h)
    (c : Cache Tree dep) (k : Cache (Block rep) dep) (correct : ∀ i, Represents (c.get i) (k.get i).lines h)
    (base level : ℕ) (seed : Tree) (x : Block rep) (valid : Represents seed x.lines h) (bs : Buckets (Route dep))
    (s : Mutable V)
    (sep : separate (⟨x.lines,seed,valid⟩::bs.flatten.map (fun i => (⟨(k.get i).lines,c.get i,correct i⟩ : View h))))
    (ids : Admits point tag pool (⟨x.lines,seed,valid⟩::bs.flatten.map (fun i => (⟨(k.get i).lines,c.get i,correct i⟩ : View h))))
    (stage : Stage g hp point tag s pool (payloads (⟨x.lines,seed,valid⟩::bs.flatten.map (fun i => (⟨(k.get i).lines,c.get i,correct i⟩ : View h))))) :
    let P := BlockState.primary hs
    let data := rankData k.get bs
    let pub := publish h c base seed bs (journal hs g level x data).steps
    let out := publishAll hp point tag g s pub.changes
    let dest := (carry P g x data).entry
    let p := plan g bs
    ∃ good : Represents pub.tree dest.lines h,
      Stage g hp point tag out.ret pool (payloads (⟨dest.lines,pub.tree,good⟩::(p.first++p.tail.flatten).map
        (fun i => (⟨(k.get i).lines,c.get i,correct i⟩ : View h)))) := by
  let P := BlockState.primary hs
  let row (i : Route dep) : View h := ⟨(k.get i).lines,c.get i,correct i⟩
  induction bs generalizing x base level seed s with
  | nil => exact ⟨valid,stage⟩
  | cons q qs ih =>
    by_cases stop : q.length+1<g
    · simpa only [rankData,journal,carry,plan,List.map_cons,List.length_map,stop,ite_true,publish,publishAll,List.flatten_cons] using
        (show ∃ pr : Represents seed x.lines h, Stage g hp point tag s pool (payloads (⟨x.lines,seed,pr⟩::(q++qs.flatten).map row)) from ⟨valid,stage⟩)
    · let r : View h := ⟨x.lines,seed,valid⟩
      let src := x::q.map k.get
      let rows := r::q.map row
      let rest := qs.flatten.map row
      let next := (group P src).ret
      let made := build base h (envelopeStream next).ret
      have done := build_ok base h next.lines pos (envelopeStream next).ret (envelope_ok next).1
      let formed : View h := ⟨next.lines,made.ret.tree,done.1⟩
      have allSep : separate (rows++rest) := by simpa only [rows,rest,r,row,List.flatten_cons,List.map_append,List.cons_append] using sep
      have allIDs : Admits point tag pool (rows++rest) := by simpa only [rows,rest,r,row,List.flatten_cons,List.map_append,List.cons_append] using ids
      have before : Stage g hp point tag s pool (payloads (rows++rest)) := by
        simpa only [rows,rest,r,row,List.flatten_cons,List.map_append,List.cons_append] using stage
      obtain ⟨inside,outside,cross⟩ := List.pairwise_append.mp allSep
      have apart : Apart P src := by
        change List.Pairwise (fun a b : Block rep => Disjoint a.lines b.lines) (x::q.map k.get)
        change List.Pairwise (fun a b : View h => Disjoint a.lines b.lines) (r::q.map row) at inside
        simpa only [List.pairwise_cons,List.pairwise_map,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,r,row] using inside
      have same : next.lines = covered rows := by
        change P.lines (group P src).ret=_
        rw [group_union P src apart]
        ext p; simp [mem_blockUnion,mem_covered,src,rows,r,row,P,BlockState.primary]
      have postSep : separate ([formed]++rest) := by
        apply List.pairwise_cons.mpr
        refine ⟨?_,outside⟩
        intro a ha; apply Finset.disjoint_left.mpr; intro p m m'
        have e : p ∈ covered rows := same ▸ m
        obtain ⟨v,mv,pv⟩ := mem_covered.mp e
        exact Finset.disjoint_left.mp (cross _ mv _ ha) pv m'
      have postAd : Admits point tag pool ([formed]++rest) := by
        intro a ma p mp; rcases List.mem_cons.mp ma with rfl|hr
        · have e : p ∈ covered rows := same ▸ mp
          obtain ⟨v,mv,hv⟩ := mem_covered.mp e
          exact allIDs _ (List.mem_append_left _ mv) p hv
        · exact allIDs _ (List.mem_append_right _ hr) p mp
      let change_ : Promotion := ⟨level+1,(collect (seed::q.map c.get)).ret,made.ret⟩
      let changed := Maintenance.promotion g hp point tag s change_
      have moved := stage_exchange hg hp point tag s pool inj rest rows [formed] before allSep postSep allIDs postAd
      have oldViews : change_.old=rows.map (fun v : View h => ChainTree.sequence v.tree) := by
        change (collect (seed::q.map c.get)).ret=_
        rw [(collect_ok _).1]
        simp [rows,r,row,List.map_map,Function.comp_def]
      have flatIDs (vs : List (View h)) : vs.flatMap (fun v => (sequence v.tree).flatMap (fun c => c.points.map tag)) =
          reportHandles tag (payloads vs) := by
        induction vs with
        | nil => rfl
        | cons v vs ihv =>
          rw [List.flatMap_cons,show payloads (v::vs)=v.payloads++payloads vs from rfl,handles_append,ihv]
          rw [View.payloads,handles_reports]
      have oldIDs : retiredHandles tag change_=reportHandles tag (payloads rows) := by
        rw [retiredHandles,oldViews,List.flatMap_map]; exact flatIDs rows
      have post : Stage g hp point tag changed.ret pool (payloads (formed::rest)) := by
        change Stage g hp point tag (transact hp point tag g s (retiredHandles tag change_) (reports none none made.ret.born)).ret pool _
        rw [oldIDs,←done.2.1]
        simpa only [payloads,List.cons_append,List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,formed,View.payloads] using moved
      obtain ⟨pr,advanced⟩ := ih made.ret.next (level+1) made.ret.tree next done.1 changed.ret postSep postAd post
      simp only [rankData,journal,carry,plan,List.map_cons,List.length_map,stop,ite_false,publish,publishAll]
      exact ⟨pr,advanced⟩

end DCH.Parametric.Outer.Catalog
