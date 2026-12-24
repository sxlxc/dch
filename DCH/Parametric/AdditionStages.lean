module

public import DCH.Parametric.CarryStages
public import DCH.Parametric.StageInsert
import Mathlib.Tactic

/-! Exact equality of both components of the catalog view after
insertion: the whole live set (including hidden inputs) and its named
envelope tree. This identifies the last carry stage with public slots. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

theorem journal_final {σ ops rep φ C} (hs : Merger.Spec (σ:=σ) ops rep φ C) (g level : ℕ)
    (x : Block rep) (bs : Buckets (Block rep)) :
    (journal hs g level x bs).final=(carry (BlockState.primary hs) g x bs).entry := by
  induction bs generalizing level x with
  | nil => rfl
  | cons b bs ih =>
    simp only [journal,carry]
    split
    · rfl
    · exact ih ..

theorem head_insert_blocks {σ ops rep φ C dep} (hs : Merger.Spec (σ:=σ) ops rep φ C)
    (s : Head rep dep) (g : ℕ) (p : Point) (z : Insertion rep dep) (raw : (s.insert hs g p).ret=some z)
    (nd : (s.ranks.flatten++s.free).Nodup) :
    let x := ((BlockState.primary hs).singleton p).ret
    let prog := plan g s.ranks
    let dest := (carry (BlockState.primary hs) g x (rankData s.blocks.get s.ranks)).entry
    z.head.ranks.flatten.map z.head.blocks.get = dest::(prog.first++prog.tail.flatten).map s.blocks.get := by
  let P := BlockState.primary hs
  let x := (P.singleton p).ret
  let prog := plan g s.ranks
  let dest := (carry P g x (rankData s.blocks.get s.ranks)).entry
  have ⟨project,complete,_,_⟩ := readJournal_ok hs g 0 s.blocks x s.ranks
  have final := complete.trans (journal_final hs g 0 x _)
  dsimp only [x,P] at project final
  cases pool : prog.retired++s.free with
  | nil => simp [Head.insert,project,show plan g s.ranks=prog from rfl,pool] at raw
  | cons r avail =>
    have state : z.head.ranks=prog.finish r ∧ z.head.blocks=(Layer.putBlock P s.blocks prog.retired r dest).ret := by
      simp only [Head.insert,project,show plan g s.ranks=prog from rfl,pool,final,Option.some.injEq] at raw
      exact ⟨(congrArg (fun y : Insertion rep dep => y.head.ranks) raw).symm,(congrArg (fun y : Insertion rep dep => y.head.blocks) raw).symm⟩
    let kept := prog.first++prog.tail.flatten
    have pre : s.ranks.flatten=prog.retired++kept := by simpa [prog,kept,List.append_assoc] using plan_partition g s.ranks
    have prior := (List.nodup_append.mp (pre ▸ nd)).1
    have after_ := (allocate_partition g s.ranks s.free r avail pool).nodup_iff.mpr nd
    rw [flatten_finish] at after_
    let get := (Layer.putBlock P s.blocks prog.retired r dest).ret.get
    have first : get r=dest := by simpa [get] using (Layer.putBlock_spec P s.blocks prog.retired r dest).1 r
    have rest : kept.map get=kept.map s.blocks.get := by
      apply List.map_congr_left
      intro a m
      have notOld : a ∉ prog.retired := fun hm => (List.nodup_append.mp prior).2.2 _ hm _ m rfl
      have ne : a≠r := fun eq => (List.nodup_cons.mp (List.nodup_append.mp after_).1).1 (eq ▸ m)
      exact ((Layer.putBlock_spec P s.blocks prog.retired r dest).1 a).trans (by simp [ne,notOld])
    change z.head.ranks.flatten.map z.head.blocks.get = dest::kept.map s.blocks.get
    rw [state.1,state.2,flatten_finish,List.map_cons]
    change get r::kept.map get=dest::kept.map s.blocks.get
    rw [first,rest]

theorem views_ext {h} (a b : List (View h)) (lines : a.map View.lines=b.map View.lines)
    (trees : a.map View.tree=b.map View.tree) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨l,ls⟩ := List.cons.inj lines
      obtain ⟨t,ts⟩ := List.cons.inj trees
      have eq : x=y := by cases x; cases y; congr
      rw [eq,ih ys ls ts]

theorem add_stages {σ ops rep φ C H D j} {hs : Merger.Spec (σ:=σ) ops rep φ C} {A : Instance H D}
    (f : Frame hs A j) (p : Point) (big : 256≤j) (room : f.epoch.count+1≤2^(j+1)) (fresh : p ∉ f.epoch.lines) :
    let z := f.add p big room fresh
    ∃ seed : View (rankBudget j), seed.lines={p} ∧ z.data.singleton.born=sequence seed.tree ∧
      CarryStages (seed::f.store.views f.valid) z.data.primary.births z.data.joins (z.after.store.views z.after.valid) := by
  let g := degree j
  let h := rankBudget j
  let pos : 0<h := Nat.add_pos_left (by decide) _
  let P := BlockState.primary hs
  let x := (P.singleton p).ret
  let q := plan g f.epoch.head.ranks
  let one := (build f.fresh h [p]).ret
  have leaf : x.lines={p} := P.leaf_set p
  obtain ⟨valid,seq,_,_,_,_⟩ := build_ok f.fresh h {p} pos [p] (single_chain p).symm
  let seed : View h := ⟨x.lines,one.tree,leaf ▸ valid⟩
  let all := f.store.views f.valid
  have sep : separate (seed::all) := by
    refine List.pairwise_cons.mpr ⟨?_,frame_separate f⟩
    intro v m; change Disjoint x.lines v.lines; rw [leaf,Finset.disjoint_singleton_left]
    exact fun h => fresh ((frame_covered f) ▸ mem_covered.mpr ⟨v,m,h⟩)
  let z := f.add p big room fresh
  let data := rankData f.epoch.head.blocks.get f.epoch.head.ranks
  let jn := (journal hs g 0 x data).steps
  let pub := publish h f.chunks one.next one.tree f.epoch.head.ranks jn
  let dest := (carry P g x data).entry
  obtain ⟨good,steps⟩ := gather_stages hs g pos f.chunks f.epoch.head.blocks f.valid one.next 0 one.tree x seed.valid f.epoch.head.ranks sep
  let row := f.store.view f.valid
  let final : List (View h) := ⟨dest.lines,pub.tree,good⟩::(q.first++q.tail.flatten).map row
  change CarryStages (seed::all) jn pub.changes final at steps
  obtain ⟨raw,head,singleton,joins,_⟩ := add_origin hs f.store g h p z.data z.returned
  have events : z.data.primary.births=jn := birth_origin hs f.epoch.head g p z.data.primary raw
  have names : z.data.joins=pub.changes := by change _=(publish h f.chunks one.next one.tree f.epoch.head.ranks jn).changes; rwa [←events]
  have blocks := head_insert_blocks hs f.epoch.head g p z.data.primary raw f.epoch.valid.1.distinct
  have trees := add_layout hs f.store g h p z.data z.returned f.epoch.valid.1.distinct
  change z.data.store.head.ranks.flatten.map z.data.store.chunks.get=(publish h f.chunks one.next one.tree f.epoch.head.ranks z.data.primary.births).tree::(q.first++q.tail.flatten).map f.chunks.get at trees
  rw [events] at trees
  have eq : z.after.store.views z.after.valid=final := by
    apply views_ext
    · change ((z.after.store.head.ranks.flatten.map _).map View.lines)=_
      simp only [List.map_map,List.map_cons,Function.comp_def,final,row,Store.view]
      change (z.after.store.head.ranks.flatten.map (fun i => (z.after.store.head.blocks.get i).lines))=
        dest.lines::(q.first++q.tail.flatten).map (fun i => (f.epoch.head.blocks.get i).lines)
      rw [←z.updated,←head]
      simpa only [List.map_map,List.map_cons,Function.comp_def] using congrArg (List.map BlockState.Store.lines) blocks
    · change ((z.after.store.head.ranks.flatten.map _).map View.tree)=_
      simp only [List.map_map,List.map_cons,Function.comp_def,final,row,Store.view]
      change z.after.store.head.ranks.flatten.map z.after.store.chunks.get=pub.tree::(q.first++q.tail.flatten).map f.chunks.get
      rwa [←z.updated]
  refine ⟨seed,leaf,?_,?_⟩
  · exact (congrArg Patch.born singleton).trans seq.symm
  · change CarryStages (seed::all) z.data.primary.births z.data.joins (z.after.store.views z.after.valid)
    rwa [events,names,eq]

end DCH.Parametric.Outer.Catalog
