module

public import DCH.Merger.Machine.ReplaceFingerDispatch

/-! Start the four finger walks at the old directory and the two
detached pivot links. All other operands for the subsequent queue
dispatcher are preserved across exactly these four walks. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s u : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room}
local notation "ctx_" => ent.scheduledContext old lost
local notation "events_" => EventArchive was I root dir (fun g => cells g A B) (locate es) prior addr old (footprint root l r A B es)

theorem BridgeEntry.MarkedDelta.after_fingers (input : ent.MarkedDelta s dir addr old lost born)
    (protected_ : ent.ProtectedEvents dir addr)
    (reads : ∀j f,j≠dir ∨ (∀i,f≠rayField i) → read u.heap j f=read s.heap j f)
    (regs : ∀k : Reg,k≠38 → u.reg k=s.reg k) :
    ent.MarkedDelta u dir addr old lost born := by
  have fr := input.frame
  have pub (i) (m : post.publicRow i) (f : Fin 9) := reads i f (.inl (fun eq => protected_.directory.2.1 (eq ▸ m)))
  have table (i : Ray) : read u.heap dir (addressField i)=read v.heap dir (addressField i) := by
    refine (reads _ _ (.inr ?_)).trans (fr.directory i)
    intro j
    obtain ⟨g,f⟩ := i
    obtain ⟨b,k⟩ := j
    cases g <;> cases f <;> cases b <;> cases k <;> decide
  have fr' : ent.CertificateFrame u dir addr := by
    refine ⟨fun i m f => (pub i m f).trans (fr.public_ i m f),
      fun q g f mf => (reads _ _ (.inl (protected_.directory.2.2.1 q g))).trans (fr.slots q g f mf),
      fun z mz f mf => (reads _ _ (.inl (protected_.event z mz).2.1)).trans (fr.event _ mz f mf),table,?_⟩
    intro i mi
    exact (regs i (by rintro rfl;contradiction)).trans (fr.ports i mi)
  have lostId (i) (mi : i∈addresses lost) : i≠dir := by
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mi
    have label : atColumn ((J).side (!d)).toFinset r.2∈finiteTags I \ finiteTags (J) := by
      rw [←input.delta.lostLabels]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.snd)
        (List.mem_map_of_mem (f:=fun x : Row => (x.1,atColumn ((J).side (!d)).toFinset x.2)) mr))
    rw [input.located r mr]
    exact (protected_.event _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp label).1).1).2.1
  have off (r) (mr : r∈born) : r.1≠dir := fun eq => input.new_ _ mr (eq ▸ protected_.directory.1)
  have birth (i) (mi : i∈addresses born) (f) : read u.heap i f=read s.heap i f := by
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mi
    exact reads _ _ (.inl (off r mr))
  have delta_ := input.delta
  have delta : AddressedDelta I (J) u lost born (!d) :=
    ⟨(regs _ (by decide)).trans delta_.lostHead,delta_.lostLinks.copy (fun i m => reads i 4 (.inl (lostId i m))),
      (regs _ (by decide)).trans delta_.newHead,delta_.newLinks.copy (fun i m => birth i m 4),delta_.lostLabels,delta_.freshLabels,delta_.lostOnce,delta_.freshOnce⟩
  refine ⟨fr',delta,input.located,input.stream.frame birth,input.new_,?_⟩
  intro r mr
  obtain ⟨x,id,st,meet,pair,private_⟩ := input.support r mr
  have fields (f) := reads x.row f (.inl (id ▸ off r mr))
  refine ⟨x,id,⟨(fields _).trans st.a,(fields _).trans st.b,(fields _).trans st.c,(fields _).trans st.d,?_⟩,meet,pair,private_⟩
  intro i
  have member : ∃g,x.cells i∈post.chain g := by
    fin_cases i <;> first
    | exact ⟨false,pair.left.members.1⟩
    | exact ⟨false,pair.left.members.2⟩
    | exact ⟨true,pair.right.members.1⟩
    | exact ⟨true,pair.right.members.2⟩
  obtain ⟨g,m⟩ := member
  apply payload_fields (st.data i)
  intro j f mf
  rcases mf with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact pub _ (post.public_cell m).1 f
  · exact pub _ (post.public_cell m).2 f

theorem BridgeEntry.MarkedDelta.recover (input : ent.MarkedDelta s dir addr old lost born) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    (layout : RetirementLayout post prior room)
    (events : events_) (packet : PublicBases I xs dir addr)
    (fingers : ∀i,read s.heap dir (rayField i)=read v.heap dir (rayField i)) (extra : Reg→Word) :
    ∃(u : Mem) (tmp : Reg→Word) (k : ℕ),(recoverFingers d).Runs (s.extend extra) (u.extend tmp) k s.size ∧
      k+rayPotential (J)≤rayPotential I+fingerCharge L.length ∧ u.heap.keys=s.heap.keys ∧
      (∀j f,j≠dir ∨ (∀i,f≠rayField i) → read u.heap j f=read s.heap j f) ∧
      ent.DispatchInput u dir addr old lost born := by
  have held := ent.protected_events table legal gp ex events packet
  have fr := input.frame
  have scene := (fr.search table private_).scene (fun _ => [])
  have parent : read s.heap l 2=some (.ptr root) := by
    obtain ⟨state,heap,st⟩ := post.staged
    have main : read t.heap l 2=some (.ptr root) := heap ▸ st.directory.parent false
    have key : l∈activeRows root l r (post.chain false) (post.chain true) post.loc := active_cases.mpr (.inl (by simp))
    exact (fr.public_ _ (.inl key) _).trans ((ent.active _ key _ (by decide)).trans main)
  have master := (fr.public_ root (.inl (active_cases.mpr (.inl List.mem_cons_self))) _).trans held.master
  have cache : RayScan.Directory s.heap dir (fun g => cells g A B) :=
    fun i => (fingers i).trans ((held.directory.2.2.2 _).trans (events.rays.cache i))
  have shell := (fr.public_ (post.loc p) (.inr (.inl (by simp [SplicePost.pivotRows]))) _).trans ent.pivot.1
  have same (f : Fin 9) (f0 : f≠0) (f7 : f≠7) : read s.heap post.guards.old.addr f=read t.heap post.guards.old.addr f := by
    have pub : post.publicRow post.guards.old.addr := .inr (.inl List.mem_cons_self)
    exact (fr.public_ _ pub _).trans (ent.foreign _ (post.public_live pub) f f7 (.inl f0))
  obtain ⟨u,tmp,k,run,bound,cache',port,keys,reads,restore⟩ :=
    post.recover_fingers table legal gp' ex' s extra scene.sources scene.points scene.headers dir parent master cache
      ((fr.ports 0 (by decide)).trans post.retiring.1) shell ((same 8 (by decide) (by decide)).trans post.detached.1)
      ((same 1 (by decide) (by decide)).trans post.detached.2)
      ((fr.ports 5 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.2.1)
      ((fr.ports 19 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.1)
  exact ⟨u,tmp,k,run,bound,keys,reads,(input.after_fingers held reads restore).dispatch table legal gp ex atlas arcs private_ layout events held port cache'⟩

end DCH.Merger.Physical.PaperReplace
