module
public import DCH.Unified.Merger.TwoPhaseEngine.StampArchive
import all DCH.Unified.Merger.SpineFront.FirstLayout
import all DCH.Unified.Merger.DisjointCoreCreate
import all DCH.Unified.Merger.SpineCore.Create
import Mathlib.Tactic

/-! All initial splitters are stored with the full protected coloring.
The construction keeps this fact on the same records as the live graph,
including after population and spine installation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume Returned values)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open DisjointCoreCreate
open TwoPhaseEngine.Stamp

open Archive Incident in
private theorem initial_boundaries {D : Directory} {I : Inputs} {f g : Heap} {s : Bank}
    {x : Data} {u : Name} {L : Log.Lists} (a : Log.Filled D I f s x u g L) :
    Boundaries (Log.ready (Log.attach x L)) := by
  rw [Log.ready,Incident.unchanged]
  obtain ⟨_,_,tab,_⟩ := a.layout
  intro d z m
  obtain ⟨_,_,_,_,side,_⟩ := tab d
  obtain ⟨_,⟨_,_,_,_,entry⟩,_⟩ := side.items z m
  have pair : CleanBound (x.lane (!d)) z.lo ∧ CleanBound (x.lane (!d)) z.hi := by
    rcases entry with ⟨_,_,_,_,bridge⟩|⟨_,_,cell⟩
    · obtain ⟨_,_,low,high,_⟩ := bridge.rows
      exact ⟨⟨fun _ => low.noHit,fun eq => by rw [low.kind] at eq;contradiction⟩,
        ⟨fun _ => high.noHit,fun eq => by rw [high.kind] at eq;contradiction⟩⟩
    obtain ⟨_,_,_,_,win,ins⟩ := cell.install
    obtain ⟨_,lay,_⟩ := ins.rows
    obtain ⟨_,_,_,_,_,low,high⟩ := lay.split
    obtain ⟨i,j,le,_⟩ := low.rows
    obtain ⟨k,l,he,_⟩ := high.rows
    rw [le,he]
    exact ⟨win.low.clean i j,win.high.clean k l⟩
  intro e me
  simp only [List.mem_cons,List.not_mem_nil,or_false] at me
  exact me.elim (fun eq => eq.symm ▸ pair.1) (fun eq => eq.symm ▸ pair.2)

open Archive Incident in
private theorem fresh_archive {x : Data} {g : Heap} (files : Log.Files x g) :
    FreshArchive (Log.ready x) := by
  intro z e
  rw [Log.ready,allSites] at e
  obtain ⟨v,n,rfl⟩ := List.mem_map.mp e
  obtain ⟨b,k⟩ := Log.group n
  have known := Incident.facts (label x) (files.facts b v k)
  obtain ⟨r,keys⟩ := known.keys
  exact ⟨by rw [keys,List.length_map],known.tree.closed⟩

open Archive Incident in
private theorem firm_archive {x : Data} {g : Heap} (files : Log.Files x g) :
    (∀ z ∈ (Log.ready x).both, ∀ i r, z.handle = .ptr i → z.storage.lookup i = some r →
        r 9 = .scalar 2 → r 0 ≠ .nil ∧ r 4 ≠ .nil) := by
  intro z e
  rw [Log.ready,allSites] at e
  obtain ⟨v,n,rfl⟩ := List.mem_map.mp e
  obtain ⟨b,k⟩ := Log.group n
  exact (Incident.facts (label x) (files.facts b v k)).tree.firm

/- Keep the concrete indexed graph through the call to finishCoreRoutine,
before it is hidden by the existential witness of the public creation theorem. -/
open Archive Incident in
private theorem close_guarded {D : Directory} {I : Inputs} {f g : Heap} {s : Bank}
    {x : Data} {u : Name} {L : Log.Lists} (a : Log.Filled D I f s x u g L)
    (dir : DirStored10 D f I.points) :
    ∃ z root k h w y, Log.close.Runs s z w (max s.size (C_core * volume I + f.keys.card)) ∧
      (small z).reg 9 = .ptr root ∧ Published D I u y root h ∧ Hits.Seed y ∧
      k = charge I y ∧ (∀ b, Chords y b) ∧ FreshArchive y ∧ y.Unanchored ∧
      (∀ d i dir, y.jump d i dir = none) ∧ Boundaries y ∧
      (∀ z ∈ y.both, ∀ i r, z.handle = .ptr i → z.storage.lookup i = some r →
        r 9 = .scalar 2 → r 0 ≠ .nil ∧ r 4 ≠ .nil) ∧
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
    fun b => initial_chords b (src b) (idx.cuts b),fresh_archive records,Log.unanchored a,idx.jumps,
    initial_boundaries a,firm_archive records,out,by rw [Nat.add_mul]; omega⟩

/-- Initialization establishes the guard invariant on both archives, with
the original cost, allocation bound and owner index. -/
theorem createSpineCore_at (D : Directory) (I : Inputs) (start : Store R_core 10)
    (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : start.heap = f) (dir : DirStored10 D f I.points)
    (left : Packet10 D f (start.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 D f (start.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t root u cost h work,
      createSpineCoreRoutine.Runs start t work (C_spine_create * volume I + f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr root ∧ GuardedRep D root I ∅ u cost h ∧
      Returned (values D I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      work + cost ≤ C_spine_create * volume I ∧
      ∃ x, Layout x root I u h ∧ (∀ b, Chords x b) ∧ FreshArchive x ∧
        x.Unanchored ∧ (∀ d i dir, x.jump d i dir = none) ∧ Boundaries x ∧
        (∀ z ∈ x.both, ∀ i r, z.handle = .ptr i → z.storage.lookup i = some r →
          r 9 = .scalar 2 → r 0 ≠ .nil ∧ r 4 ≠ .nil) ∧
        AtGraph D root I ∅ u cost h x := by
  have _nodup := And.intro na nb
  obtain ⟨v,x,u,g,L,one,filled⟩ := buildOwners_runs D I start f a b legal heap dir left right
  obtain ⟨w,root,cost,j,closeWork,y,two,top,pub,seed,fee,fixed,fresh,vacant,nil,clean,firm,out,price⟩ :=
    close_guarded filled dir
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
    ptr,⟨y,j,tab,g',live,logic,stored,fee,ov,hdr,fresh.guards⟩,
    ⟨a₀,final.eq,final.sep,hf,by rw [←tapePtr,←keep] at tape; exact tape⟩,finalBudget.2,
    y,⟨⟨_,_,_,live,ov⟩,logic,hdr⟩,fixed,fresh,vacant,nil,clean,firm,_,_,_,live,logic,stored,fee,ov,hdr⟩

theorem createSpineCore_with_guards (D : Directory) (I : Inputs) (start : Store R_core 10)
    (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : start.heap = f) (dir : DirStored10 D f I.points)
    (left : Packet10 D f (start.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 D f (start.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t root u cost h work,
      createSpineCoreRoutine.Runs start t work (C_spine_create * volume I + f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr root ∧ GuardedRep D root I ∅ u cost h ∧
      Returned (values D I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      work + cost ≤ C_spine_create * volume I ∧
      ∃ x, Layout x root I u h ∧ (∀ b, Chords x b) ∧ FreshArchive x := by
  obtain ⟨t,root,u,c,h,n,go,ptr,rep,ret,paid,x,lay,chords,fresh,_⟩ :=
    createSpineCore_at D I start f a b legal heap dir left right na nb
  exact ⟨t,root,u,c,h,n,go,ptr,rep,ret,paid,x,lay,chords,fresh⟩

end DCH.Unified.Merger.SpineFront
