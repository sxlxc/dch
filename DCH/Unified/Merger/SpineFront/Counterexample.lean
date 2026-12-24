module
public import DCH.Unified.Merger.SpineFront.Conflict
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath (State)
open Extract

open DisjointCoreCreate

open Archive Incident in
private theorem close_fixed {D : Directory} {I : Inputs} {f g : Heap} {s : Bank}
    {x : Data} {u : Name} {L : Log.Lists} (a : Log.Filled D I f s x u g L)
    (dir : DirStored10 D f I.points) :
    ∃ z root k h w peak y, Log.close.Runs s z w peak ∧
      (small z).reg 9 = .ptr root ∧ Published D I u y root h ∧ Hits.Seed y ∧
      k = charge I y ∧ Chords y true ∧
      TieBookWrapper.Returned (TieBookWrapper.values D I ∅ u) z.heap h f ((small z).reg 0) I.visible := by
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
  obtain ⟨z,root,t,k,two,ptr,rep,out,_⟩ := idx.finish m.legal after_ (Log.mapped m L)
    ((Relabel.visible (label v) x).trans m.sym) src names (Relabel.order (x:=x) (label v) m.order)
    part head base dir (Log.initialTrees records) (Log.originalHits a)
  have fixed : Chords y true := by
    intro c mc
    have mem := List.mem_map_of_mem (f:=Cut.symbolic) mc
    rw [idx.cuts] at mem
    have inc := Cuts.order (gaps I false) (MergerInit.source I true)
    change ((cutPlan I true).flatMap Cuts.ends).Sublist (MergerInit.source I true) at inc
    have sourceEq : MergerInit.source I true = source I ∅ true := (initial_sources I).2.symm
    rw [sourceEq,←src] at inc
    exact ⟨inc.subset (List.mem_flatMap.mpr ⟨_,mem,by simp [Cuts.ends,Cut.symbolic]⟩),
      inc.subset (List.mem_flatMap.mpr ⟨_,mem,by simp [Cuts.ends,Cut.symbolic]⟩)⟩
  exact ⟨z,root,_,t,_,_,y,two,ptr,rep,Log.seeded a rep,rfl,fixed,out⟩

/-- A genuine creation followed by a legal, supplied deletion. The failure
holds for every interpretation of the same physical header and lanes. -/
theorem reachable :
    ∃ (D : Directory) (I J : Inputs) (p : Point) (root cost : ℕ) (u : Name)
        (h f : Heap) (s : State) (start built : Store R_core 10) (work peak : ℕ),
      I.left = [] ∧ I.right.length = 5 ∧
      createSpineCoreRoutine.Runs start built work peak ∧
      SpineCoreRep D root I ∅ u cost h ∧
      TieBookWrapper.Returned (TieBookWrapper.values D I ∅ u) built.heap h f
        (built.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      PerturbedEdit I ∅ true p [] J ∅ false ∧
      Split s.heap h f ∧ s.reg 2 = .ptr (u p) ∧ s.reg 31 = .ptr root ∧
      DirStored10 D f (I.points ∪ ([] : List Point).toFinset) ∧ Supplied D f (s.reg 1) false [] ∧
      (∀ x, Layout x root I u h → Tip x p ∧ ∀ data ext, ¬ Surviving x data J ext) := by
  obtain ⟨B,_,legal,nil,len,_⟩ := long_deletion 4
  let I : Inputs := ⟨[],B.left⟩
  have ok : I.Legal := ⟨by simpa [I,nil] using legal.2,legal.1⟩
  obtain ⟨D,g,ds⟩ := directory_exists I.points
  obtain ⟨f,w,ids,sub,pkt,nd,_⟩ := packet_exists D g I.right
  have dir := InitLane.dir_keep sub ds
  let start : Store R_core 10 := ⟨fun i => if i.val = 1 then w else .nil,f⟩
  obtain ⟨v,x,u,g,L,one,filled⟩ := buildOwners_runs D I start f [] ids ok rfl dir rfl pkt
  obtain ⟨w,root,cost,j,_,_,y,two,top,pub,seed,fee,fixed,out⟩ := close_fixed filled dir
  obtain ⟨a₀,eq,sep,off,tape⟩ := out.parts
  obtain ⟨part,af⟩ := (show Split w.heap a₀ (j ∪ f) from ⟨eq,sep⟩).swap off
  obtain ⟨graph,logic,baseDir⟩ := pub
  obtain ⟨v₀,g',tab,run₀,part₀,live,rootPtr,tapePtr⟩ :=
    DisjointCore.Origins.populate_runs graph logic seed part top
  obtain ⟨z,three,eq₀⟩ := inCore_runs run₀
  subst v₀
  obtain ⟨frame,gf⟩ := part₀.swap af
  have stored : Bases D I y g' := by
    refine ⟨?_,baseDir.inj,baseDir.realBase⟩
    intro q mq hit
    exact gf _ (Finmap.mem_keys.mp hit) (Finmap.mem_of_lookup_eq_some (dir.1 q mq).choose_spec.1)
  obtain ⟨t,h,four,part,ov,hdr,keep,_⟩ := SpineCore.Init.initSpine_runs live logic seed.initial part₀ rootPtr
  have run : createSpineCoreRoutine.Runs start t _ _ :=
    Routine.seq_runs (Bands.pin 8) (Routine.seq_runs (Bands.pin 8)
      (Routine.seq_runs (Bands.pin 8) one two) three) four
  have rep : SpineCoreRep D root I ∅ u cost h := ⟨y,j,tab,g',live,logic,stored,fee,ov,hdr⟩
  obtain ⟨final,hf⟩ := part.swap af
  have out : TieBookWrapper.Returned (TieBookWrapper.values D I ∅ u) t.heap h f
      ((small t).reg 0) I.visible := ⟨a₀,final.eq,final.sep,hf,by rw [keep,tapePtr];exact tape⟩
  have old : Layout y root I u h := ⟨⟨_,_,_,live,ov⟩,logic,hdr⟩
  obtain ⟨p,mp,tip⟩ := has_tip logic live.graph fixed rfl len
  have edit := deletion ok rfl mp
  obtain ⟨_,_,_,sep,_⟩ := out.parts
  let s : State := ⟨fun i => if i = 2 then .ptr (u p) else if i = 31 then .ptr root else .nil,h ∪ f⟩
  refine ⟨D,I,_,p,root,cost,u,h,f,s,start,t,_,_,rfl,len,run,rep,out,edit,⟨rfl,sep⟩,
    rfl,rfl,by simpa using dir,fun _ => ⟨[],rfl,by simp [DirStored10]⟩,?_⟩
  intro data layout
  have chords := old.chords layout fixed
  have other := (old.transfer layout edit.pivot.1 edit.pivot.2.1 fixed chords).mp tip
  exact ⟨other,fun _ _ => no_surviving layout chords other edit⟩

/-- Even with unlimited work and space and existential choice of the output
heap, the lane, surviving cuts and endpoint requirements are incompatible. -/
theorem no_total_front :
    ¬ ∀ (D : Directory) (I J : Inputs) (p : Point) (root k : ℕ) (u : Name)
        (h f : Heap) (s : State),
      SpineCoreRep D root I ∅ u k h →
      PerturbedEdit I ∅ true p [] J ∅ false →
      Split s.heap h f → s.reg 2 = .ptr (u p) → s.reg 31 = .ptr root →
      DirStored10 D f (I.points ∪ ([] : List Point).toFinset) → Supplied D f (s.reg 1) false [] →
      ∃ x data ext, Layout x root I u h ∧ Surviving x data J ext := by
  intro all
  obtain ⟨D,I,J,p,root,k,u,h,f,s,_,_,_,_,_,_,_,rep,_,edit,sp,ptr,top,dir,pkt,impossible⟩ :=
    reachable
  obtain ⟨x,data,ext,layout,res⟩ := all D I J p root k u h f s rep edit sp ptr top dir pkt
  exact (impossible x layout).2 data ext res

end DCH.Unified.Merger.SpineFront
