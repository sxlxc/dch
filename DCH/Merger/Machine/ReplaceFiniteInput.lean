module

public import DCH.Merger.Machine.ReplaceFiniteArchived

/-! Feed the public equality delta to the finite Replace dispatcher.
The input image is indexed by the pre-edit geometry; all old support
and contact witnesses are recovered from its locator and room records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan Overlay CertificateDifference CertificateEventDelta
open SupportSeek
open scoped Classical

structure FiniteArchive (h : Storage) (I : Inputs) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (addr : Tagged→ℕ) (sourceRows : List ℕ) : Prop where
  unique : Set.InjOn addr I.eventSet
  index : EndpointIndex.Image h I room addr I.eventSet
  distinct : Set.InjOn (fun q => room q false) I.points
  column : ∀z∈I.eventSet,z.tag=.finite → Column h (addr z,z.point.1)
  partner : ∀z∈I.eventSet,z.tag=.finite → NativePartners.Linked h loc I.left.toFinset I.right.toFinset false (addr z) z
  privateSources : ∀z∈I.eventSet,z.tag=.finite → addr z∉sourceRows
  privateRooms : ∀z∈I.eventSet,z.tag=.finite → ∀q∈I.points,∀f,room q f≠addr z

variable {was : Storage} {t v s : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}

/-- Physical rows of the old finite index or the pivot that the certificate
phase must retain. The two source guards stay in the detached pivot shell. -/
inductive BridgeEntry.FiniteRead (ent : BridgeEntry post prior v room) (addr : Tagged→ℕ) : ℕ→Fin 9→Prop
  | event (z f) : z∈I.eventSet → z.tag=.finite → f∈[0,2,3,7] → ent.FiniteRead addr (addr z) f
  | pivot : ent.FiniteRead addr (post.loc p) (SharedHandle.side d)
  | shell (g) : ent.FiniteRead addr post.guards.old.addr (guardField g)
  | face (q g) : ent.FiniteRead addr (room q g) 1
  | slot (q g) : ent.FiniteRead addr (room q false) (incidentField g)

theorem BridgeEntry.finite_input (ent : BridgeEntry post prior v room) {regs}
    (old : Ready ⟨regs,was⟩ I dir l r A B es) (edit : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    {addr : Tagged→ℕ} (archive : FiniteArchive was I (locate es) prior addr (footprint dir l r A B es))
    (queues : Bool→List RetiredEntry) {lost born : List Row} (delta : AddressedDelta I (I.replace d p L) s lost born (!d))
    (locates : ∀r∈lost,r.1=addr (atColumn ((I.replace d p L).side (!d)).toFinset r.2))
    (support : ∀r∈born,BirthSupport (ent.context queues) s.heap r) (stream : Stream s.heap born)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (pivotPort : s.reg 49=v.reg 49)
    (frame : ent.SearchFrame s)
    (reads : ∀j f,ent.FiniteRead addr j f → read s.heap j f=read v.heap j f) :
    FiniteInput (ent.context queues) I d p L addr s lost born := by
  let J := I.replace d p L
  let W := ent.context queues
  have coords (q : Point) : q∈(A++B).map Cell.point ↔ q∈I.points := by
    simp [List.map_append,old.left,old.right,Inputs.points]
  have private_ {z} (seen : z∈I.eventSet) (finite : z.tag=.finite) := archive.privateSources z seen finite
  have copy {z f w} (seen : z∈I.eventSet) (finite : z.tag=.finite) (field : f∈[0,2,3,7])
      (rd : read was (addr z) f=some w) : read s.heap (addr z) f=some w := by
    have prior_ := post.privateRows _ (private_ seen finite) f w rd
    rw [reads _ _ (.event _ f seen finite field)]
    by_cases seven : f=7
    · subst f;exact (ent.oldSeven _ (Retained.read_live rd) (Retained.read_live prior_)).trans prior_
    · exact (ent.foreign _ (Retained.read_live prior_) f seven (.inr (fun q m a => archive.privateRooms z seen finite q ((coords q).mp m) a))).trans prior_
  have columns {z} (seen : z∈I.eventSet) (finite : z.tag=.finite) : Column s.heap (addr z,z.point.1) := by
    obtain ⟨b,pos,num,den⟩ := archive.column z seen finite
    exact ⟨b,pos,copy seen finite (by decide) num,copy seen finite (by decide) den⟩
  have encoded {z} (seen : z∈I.eventSet) (finite : z.tag=.finite) :
      NativePartners.Linked s.heap post.loc I.left.toFinset I.right.toFinset false (addr z) z := by
    obtain ⟨u,w,adj,mix,span,links⟩ := archive.partner z seen finite
    refine ⟨u,w,adj,mix,span,?_⟩
    rw [post.stable u (mem_upperChain.mpr adj.1),post.stable w (mem_upperChain.mpr adj.2.1)]
    exact ⟨copy seen finite (by decide) links.1,copy seen finite (by decide) links.2⟩
  have disjoint_ {z} (seen : z∈I.eventSet) (finite : z.tag=.finite) (q f) : room q f≠addr z := by
    rcases ent.roomOrigin q f with ⟨u,m,eq⟩|new_|root
    · rw [eq];exact archive.privateRooms z seen finite u ((coords u).mp m) f
    · obtain ⟨_,_,num,_⟩ := archive.column z seen finite
      exact fun eq => new_ (eq ▸ Retained.read_live (post.privateRows _ (private_ seen finite) _ _ num))
    · rw [root];exact fun eq => private_ seen finite (by simp [←eq,footprint])
  have lostSeen (u) (mu : u∈lost) : atColumn (J.side (!d)).toFinset u.2∈I.eventSet := by
    let z := atColumn (J.side (!d)).toFinset u.2
    have hz : z∈finiteTags I \ finiteTags J := delta.lostLabels ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.snd) (List.mem_map_of_mem (f:=fun x : Row => (x.1,atColumn (J.side (!d)).toFinset x.2)) mu))
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1
  have faces (q) (_ : q∈I.visible) (b : Bool) := reads _ _ (.face q b)
  have packet (g z) (inc : z∈finiteIncident I p g) := by
    obtain ⟨seen,finite,_⟩ := Finset.mem_filter.mp inc
    exact ent.archived_packet old edit gp ex atlas arcs queues frame addr inc (columns seen finite) (encoded seen finite)
      (disjoint_ seen finite) faces (reads _ _ .pivot) (reads _ _ (.shell g))
  have seenPivot := ready_visible_coord old edit.exposed
  have pivotEq := post.stable p edit.exposed
  obtain ⟨item,mem,_,id⟩ := old.item seenPivot
  have publicId : post.loc p∈footprint dir l r A B es := by rw [pivotEq,←id];simp [footprint,List.mem_map_of_mem (f:=Item.addr) mem]
  obtain ⟨o,fo,at_⟩ := post.oldRoom
  have oldRoom := (atlas_slots_at atlas arcs seenPivot).first
  have r49 : s.reg 49=.ptr (room p true) := by
    rw [pivotPort,ent.ports _ (by decide),ent.carried p seenPivot]
    exact at_.trans (Option.some.inj (fo.symm.trans oldRoom))
  have idx (q) (m : q∈I.points) (g) {w} (rd : read was (prior q false) (incidentField g)=some w) :
      read s.heap (room q false) (incidentField g)=some w :=
    (reads _ _ (.slot q g)).trans (ent.readRoom q ((coords q).mpr m) false _ (by cases g <;> decide) _ rd)
  have images : EndpointIndex.Image s.heap I room addr I.eventSet := fun q m g =>
    ⟨fun z hz k => idx q m g ((archive.index q m g).1 z hz k),fun dis => idx q m g ((archive.index q m g).2 dis)⟩
  have scene := frame.scene queues
  refine ⟨archive.unique,locates,scene.points,support,stream,nil_,zero,scene.sources,scene.headers d,r49,
    fun q m => frame.carry q (.inl (mem_upperChain.mpr m)) (ent.oldRooms q ((coords q).mpr (upperVertices_subset _ m))),images,?_,?_,?_,?_,?_,?_⟩
  · intro q mq x mx eq
    change room q false=room x false at eq
    rw [ent.carried q ((coords q).mpr mq),ent.carried x ((coords x).mpr mx)] at eq
    exact archive.distinct mq mx eq
  · intro u mu
    rw [locates u mu]
    exact encoded (lostSeen u mu) rfl
  · intro g z m
    obtain ⟨P,present,_⟩ := packet g z (Finset.mem_inter.mp m).1
    exact ⟨P,present⟩
  · intro z m eq
    obtain ⟨seen,finite,_⟩ := Finset.mem_filter.mp m
    exact private_ seen finite (eq ▸ publicId)
  · intro g z m
    obtain ⟨_,_,c,cm,contact⟩ := packet g z (Finset.mem_inter.mp m).1
    refine ⟨c,contact,?_⟩
    intro b y my same
    obtain ⟨seen,finite,_⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp my).1
    have sh : c.addr∈footprint dir l r A B es := by
      simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inl (List.mem_map_of_mem (f:=Cell.addr) (Retained.side_in cm))))))
    exact private_ seen finite (same ▸ sh)
  · intro u m
    obtain ⟨b,pos,num,den⟩ := columns (lostSeen u m) rfl
    exact ⟨b,pos,(locates u m) ▸ num,(locates u m) ▸ den⟩

end DCH.Merger.Physical.PaperReplace
