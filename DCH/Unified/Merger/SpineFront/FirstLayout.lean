module
public import DCH.Unified.Merger.SpineFront.Conflict
import all DCH.Unified.Merger.SpineFront.Layout
import all DCH.Unified.Merger.DisjointCoreCreate
import all DCH.Unified.Merger.SpineCore.Create
import Mathlib.Tactic

/-! The initial shortcut definitions are chords of the actual source lanes.
Both facts are determined by the stored addresses and the tagged coordinates.
Creation returns the same cost and space bounds as the public initializer. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume Returned values)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

section
variable {x y : Data} {I : Inputs} {u : Name} {root : ℕ} {h : Heap}

/-- The two head pointers are fields 6 and 7. The next link is always field 2. -/
theorem Layout.cuts_on (a : Layout x root I u h) (b : Layout y root I u h) (d : Bool) :
    (x.cuts d).map Cut.addr = (y.cuts d).map Cut.addr := by
  obtain ⟨_,_,_,live,ov⟩ := a.physical
  obtain ⟨_,_,_,live',ov'⟩ := b.physical
  apply unique (walk ov.toMask (paths live d .cut)) (walk ov'.toMask (paths live' d .cut))
  have headers := Option.some.inj (a.header.symm.trans b.header)
  cases d
  · exact congrFun headers 6
  exact congrFun headers 7

/-- Another interpretation of the initialized heap must have the same
tagged chord endpoints, even if the two interpretations use different records
as witnesses for the logical invariant. -/
theorem Layout.chords_on (a : Layout x root I u h) (b : Layout y root I u h)
    {d : Bool} (fixed : Chords x d) : Chords y d := by
  intro c mc
  have m := List.mem_map_of_mem (f:=Cut.addr) mc
  rw [←a.cuts_on b d] at m
  obtain ⟨z,mz,addr⟩ := List.mem_map.mp m
  obtain ⟨q,lk,l,r,⟨l₀,ll,lv⟩,⟨r₀,rl,rv⟩⟩ := stored_cut a mz
  obtain ⟨q',lk',l',r',⟨l₁,ll',lv'⟩,⟨r₁,rl',rv'⟩⟩ := stored_cut b mc
  rw [addr] at lk
  have eq := Option.some.inj (lk.symm.trans lk')
  have lc := Word.ptr.inj (l.symm.trans ((congrFun eq 0).trans l'))
  have rc := Word.ptr.inj (r.symm.trans ((congrFun eq 1).trans r'))
  rw [lc] at ll
  rw [rc] at rl
  have eqL := Option.some.inj (ll.symm.trans ll')
  have eqR := Option.some.inj (rl.symm.trans rl')
  have tagged {p q : TaggedPoint} (same : ∀ j : Fin 10, j.val < 3 → cutPointRow p j = cutPointRow q j) :
      p = q := by
    cases p
    cases q
    have fst := Word.scalar.inj (same 0 (by decide))
    have snd := Word.scalar.inj (same 1 (by decide))
    have tag := Tag.code_injective (Nat.cast_injective (R:=ℝ) (Word.scalar.inj (same 2 (by decide))))
    congr
    exact Prod.ext fst snd
  have L := tagged fun j hj => (lv j hj).symm.trans ((congrFun eqL j).trans (lv' j hj))
  have R := tagged fun j hj => (rv j hj).symm.trans ((congrFun eqR j).trans (rv' j hj))
  rw [←L,←R,b.logical.sources,←a.logical.sources]
  exact fixed z mz

end

open DisjointCoreCreate

/-- Each shortcut is drawn from a pair in the initial gap scan of the opposite
lane. The scan's endpoint list is a sublist of the lane being clipped. -/
private theorem initial_chords {I : Inputs} {y : Data} (b : Bool)
    (src : (y.lane b).map Loc.point = source I ∅ b)
    (cuts : (y.cuts b).map Cut.symbolic = cutPlan I b) : Chords y b := by
  intro c mc
  have mem := List.mem_map_of_mem (f:=Cut.symbolic) mc
  rw [cuts] at mem
  have inc := Cuts.order (gaps I (!b)) (MergerInit.source I b)
  change ((cutPlan I b).flatMap Cuts.ends).Sublist (MergerInit.source I b) at inc
  have sourceEq : MergerInit.source I b = source I ∅ b := by
    cases b
    · exact (initial_sources I).1.symm
    exact (initial_sources I).2.symm
  rw [sourceEq,←src] at inc
  exact ⟨inc.subset (List.mem_flatMap.mpr ⟨_,mem,by simp [Cuts.ends,Cut.symbolic]⟩),
    inc.subset (List.mem_flatMap.mpr ⟨_,mem,by simp [Cuts.ends,Cut.symbolic]⟩)⟩

/- Keep the concrete indexed graph through the call to finishCoreRoutine,
before it is hidden by the existential witness of the public creation theorem. -/
open Archive Incident in
private theorem close_first {D : Directory} {I : Inputs} {f g : Heap} {s : Bank}
    {x : Data} {u : Name} {L : Log.Lists} (a : Log.Filled D I f s x u g L)
    (dir : DirStored10 D f I.points) :
    ∃ z root k h w y, Log.close.Runs s z w (max s.size (C_core * volume I + f.keys.card)) ∧
      (small z).reg 9 = .ptr root ∧ Published D I u y root h ∧ Hits.Seed y ∧
      k = charge I y ∧ (∀ b, Chords y b) ∧
      Returned (values D I ∅ u) z.heap h f ((small z).reg 0) I.visible ∧
      w + k ≤ (C_core + 3256) * volume I := by
  obtain ⟨_,m,tab,ports⟩ := a.layout
  let v := Log.attach x L
  let y := Log.ready v
  obtain ⟨g,part,sub,inv,records⟩ := Log.layout m tab
  have body := Log.assemble m sub inv records
  have hd := Log.heads m tab ports
  have after_ : Assembled y g := by
    rw [show y = v from Incident.unchanged v]
    exact body
  have idx := Log.indexing a records
  have src (b : Bool) : (y.lane b).map Loc.point = source I ∅ b :=
    (Relabel.point (label v) x b).trans (m.sources b)
  have names : ∀ p ∈ I.visible, ∃ z ∈ y.lane (Tie.leader I ∅ p),
      z.point = real ∅ (Tie.leader I ∅ p) p ∧ z.addr = u p := by
    intro p n
    obtain ⟨q,n,e,i⟩ := m.names _ n
    exact ⟨_,List.mem_map_of_mem (f:=Relabel.loc (label v)) n,e,i⟩
  have base : Bases D I y g := by
    refine ⟨?_,m.bases.inj,?_⟩
    · intro p n hit
      exact part.sep _ (Finmap.mem_keys.mp hit) (Finmap.mem_of_lookup_eq_some (dir.1 p n).choose_spec.1)
    rw [show y.all = v.all.map (Relabel.loc (label v)) from Incident.everything ..]
    intro z n
    obtain ⟨q,nq,rfl⟩ := List.mem_map.mp n
    exact m.bases.realBase q nq
  have head : Heads (small s) y := by
    intro i
    rw [show headerRow y = headerRow v from Incident.header_eq ..]
    exact hd i
  obtain ⟨z,root,t,k,two,ptr,rep,out,bound⟩ := idx.finish m.legal after_ (Log.mapped m L)
    ((Relabel.visible (label v) x).trans m.sym) src names (Relabel.order (x:=x) (label v) m.order)
    part head base dir (Log.initialTrees records) (Log.originalHits a)
  have cap := idx.capacity m.legal after_ src
  rw [Log.mass] at cap
  change k + charge I y ≤ C_core * volume I at bound
  have pos : 1 ≤ volume I := by unfold volume; omega
  exact ⟨z,root,_,t,_,y,two.mono le_rfl (le_max_right ..),ptr,rep,Log.seeded a rep,rfl,
    fun b => initial_chords b (src b) (idx.cuts b),out,by rw [Nat.add_mul]; omega⟩

/-- The real creation trace installs chords on both sides. This extra property
is about initialization only, since a later deletion can remove a chord tip. -/
theorem createSpineCore_with_chords (D : Directory) (I : Inputs) (start : Store R_core 10)
    (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : start.heap = f) (dir : DirStored10 D f I.points)
    (left : Packet10 D f (start.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 D f (start.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t root u cost h work,
      createSpineCoreRoutine.Runs start t work (C_spine_create * volume I + f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr root ∧ SpineCoreRep D root I ∅ u cost h ∧
      Returned (values D I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      work + cost ≤ C_spine_create * volume I ∧
      ∃ x, Layout x root I u h ∧ ∀ b, Chords x b := by
  have _nodup := And.intro na nb
  obtain ⟨v,x,u,g,L,one,filled⟩ := buildOwners_runs D I start f a b legal heap dir left right
  obtain ⟨w,root,cost,j,closeWork,y,two,top,pub,seed,fee,fixed,out,price⟩ := close_first filled dir
  have pos : 1 ≤ volume I := by unfold volume; omega
  have limit := DisjointCoreCreate.total C_core ownerRate _ _ _ _ _ pos one.output_size price
  have before := (Routine.seq_runs (Bands.pin 8) one two).mono le_rfl limit.1
  obtain ⟨a₀,eq,sep,off,tape⟩ := out.parts
  obtain ⟨part,af⟩ := (show Split w.heap a₀ (j ∪ f) from ⟨eq,sep⟩).swap off
  obtain ⟨graph,logic,baseDir⟩ := pub
  obtain ⟨v₀,g',tab,run₀,part₀,live,rootPtr,tapePtr⟩ :=
    DisjointCore.Origins.populate_runs graph logic seed part top
  obtain ⟨z,three,eq₀⟩ := inCore_runs run₀
  subst v₀
  obtain ⟨_,gf⟩ := part₀.swap af
  have stored : Bases D I y g' := by
    refine ⟨?_,baseDir.inj,baseDir.realBase⟩
    intro q mq hit
    exact gf _ (Finmap.mem_keys.mp hit) (Finmap.mem_of_lookup_eq_some (dir.1 q mq).choose_spec.1)
  have cap := logic.capacity
  unfold slots at cap
  have pop := three.mono (show _ ≤ 39500 * volume I by have := logic.size; omega)
    (Nat.add_le_add_left logic.size w.size)
  have full := Routine.seq_runs (Bands.pin 8) before pop
  have bounds : max ((C_core + ownerRate + 3257) * volume I + f.keys.card)
      (w.size + 8 * volume I) ≤ C_create * volume I + f.keys.card ∧
      ownerRate * volume I + 1 + closeWork + 1 + 39500 * volume I + cost ≤ C_create * volume I := by
    have size := before.output_size
    have paid := limit.2
    unfold C_create
    simp only [Nat.add_mul,Store.size] at size paid ⊢
    omega
  have run := full.mono le_rfl bounds.1
  obtain ⟨t,h,four,part,ov,hdr,keep,ptr⟩ := SpineCore.Init.initSpine_runs live logic seed.initial part₀ rootPtr
  have finalBudget := SpineCore.budget createAllowance.property pos run.output_size bounds.2
  obtain ⟨final,hf⟩ := part.swap af
  exact ⟨t,root,u,cost,h,_,(Routine.seq_runs (Bands.pin 8) run four).mono le_rfl finalBudget.1,
    ptr,⟨y,j,tab,g',live,logic,stored,fee,ov,hdr⟩,
    ⟨a₀,final.eq,final.sep,hf,by rw [←tapePtr,←keep] at tape; exact tape⟩,finalBudget.2,
    y,⟨⟨_,_,_,live,ov⟩,logic,hdr⟩,fixed⟩

end DCH.Unified.Merger.SpineFront
