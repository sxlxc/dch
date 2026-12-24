module

public import DCH.Merger.Machine.ReplaceRegisteredEntry

/-! From the returned marked-window difference to the complete input of
FindBridge. The two finite incident slots, four ray slots, retired lists,
and public right guard are all updated by this one execution. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

def finiteEntry (d : Bool) : Routine (R+R) F := .seq (low 5) ((SupportSeek.finitePhase d).bank R) registerEntry

/-- Storage owned by the source and the old certificate when the finite
difference returns. Private endpoint-index fields can alias no public handle. -/
structure BridgeEntry.DirectoryInput (ent : BridgeEntry post prior v room) (s : Mem) (dir : ℕ)
    (addr : Tagged→ℕ) (old : Ray→Option RayRow) : Prop where
  frame : ent.SearchFrame s
  reservedRows : ∀j,ent.SearchRow j → j∈s.heap.keys ∧ j≠dir ∧ ∀g z,z∈remaining I (J) p g → j≠addr z
  separate : ∀q,q∈I.visible ∨ q∈(J).points → ∀z∈I.points,post.loc q≠room z false
  incoming : ∀q∈(J).points,read s.heap (post.loc q) 5=read v.heap (post.loc q) 5
  port : s.reg 38=.ptr dir
  cache : RayScan.Directory s.heap dir post.chain
  table : Table s.heap dir old
  stored : Stamped s.heap old
  correct : Correct I old
  rayId : ∀i,∀e∈old i,e.addr=addr (directed i.2 e)
  rooms : ∀i,∀e∈old i,∀x g,room x g≠e.addr
  partners : ∀i,∀e∈old i,NativePartners.Linked s.heap post.loc I.left.toFinset I.right.toFinset i.2 e.addr (directed i.2 e)

private theorem stream_fields {h k : Storage} {rs : List Row} (rs_ : Stream h rs)
    (get : ∀j,∀f : Fin 9,f∈[0,1,7] → read k j f=read h j f) : Stream k rs := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨⟨w,pos,x,den⟩,next,tail⟩ := rs_
    exact ⟨⟨w,pos,(get _ 0 (by decide)).trans x,(get _ 7 (by decide)).trans den⟩,(get _ 1 (by decide)).trans next,ih tail⟩

theorem BridgeEntry.enter_from_delta (ent : BridgeEntry post prior v room)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (s : Mem) (extra : Reg→Word) (dir : ℕ)
    (addr : Tagged→ℕ) (old : Ray→Option RayRow) {lost born}
    (delta : AddressedDelta I (J) s lost born (!d)) (archive : ent.DirectoryInput s dir addr old)
    (support : SupportSeek.FiniteInput (ent.scheduledContext old lost) I d p L addr s lost born) :
    let W := ent.scheduledContext old lost
    ∃(u : Mem) (tmp : Reg→Word) (qs : List Ticket) (now : Ray→Option RayRow),
      (finiteEntry d).Runs (s.extend extra) (u.extend tmp) (SupportSeek.phaseCost d L.length+updateCost+51) (s.size+4) ∧ u.size≤s.size+4 ∧
      Prepared W I (J) p u ∧ Scheduled W I (J) p u qs ∧ Correct (J) now ∧ PhysicalRays W dir old now u ∧
      (∀i,RequestData W I (J) p u.heap i old now) ∧
      EndpointIndex.Image u.heap I room addr (I.eventSet \ EventIndex.removeTags I (J) p) ∧
      (∀i j,i≠j → ∀e∈now i,∀a∈now j,e.addr≠a.addr) ∧ (∀q∈qs,∀i,∀e∈now i,e.addr≠q.id) ∧
      (∀i,∀e∈now i,e.addr∉s.heap.keys ∨ ∃g,e∈old (g,i.2)) ∧
      W.lo.map Cell.point=post.guards.left.getLast? ∧ W.hi.map Cell.point=post.guards.right.head? ∧
      (∀x∈(J).points,post.loc x∈u.heap.keys ∧ read u.heap (post.loc x) 5=read (resetGuard v.heap post.loc post.guards.right) (post.loc x) 5) ∧
      (∀q∈qs,q.id∈addresses born ∨ ∃g,q.tagged∈remaining I (J) p g ∧ q.id=addr q.tagged) ∧
      (∀j∈s.heap.keys,j∈u.heap.keys) ∧ AllocationCover s.heap u.heap now ∧
      (∀j∈s.heap.keys,∀f,(j≠dir ∨ ∀i,f≠addressField i) →
        ((∀g z,z∈remaining I (J) p g → j≠addr z) ∨ f∉[2,3,4,5,6]) →
        ((∀q∈I.points,j≠room q false) ∨ f∉[5,6]) → ((∀i,∀e∈lostRay (J) old i,j≠e.addr) ∨ f≠4) →
        ((∀x∈post.guards.right.head?,j≠post.loc x) ∨ f≠5) → read u.heap j f=read s.heap j f) ∧
      ∀j : Reg,j∈[0,1,2,3,5,16,17,19,24,25,26,27,38,49] → u.reg j=s.reg j := by
  let W := ent.scheduledContext old lost
  obtain ⟨w,qs,run,queue,origin,index,keys,_,oldFields,write,regs⟩ := SupportSeek.finite_phase ok legal gp gp' ex ex' delta support
  have pureField (j) (f : Fin 9) (mf : f∈[0,1,7]) : read w.heap j f=read s.heap j f := by
    apply write j f (.inr ?_) (.inr ?_)
    all_goals rcases (by simpa using mf : f=0 ∨ f=1 ∨ f=7) with rfl|rfl|rfl <;> decide
  have preserved : ent.SearchFrame w := by
    refine archive.frame.transfer ?_ (fun _ m => keys ▸ m) ?_
    · intro j mj f no5 no6
      exact write j f (.inl (archive.reservedRows j mj).2.2) (.inr (by simp [no5,no6]))
    · intro j mj;apply regs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mj
      rcases mj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have dirFields (f) : read w.heap dir f=read s.heap dir f := by
    apply write dir f (.inl ?_) (.inl (fun q _ => Ne.symm (archive.reservedRows _ (.slot q false)).2.1))
    intro g z m
    obtain ⟨P,stored⟩ := support.packets g z m
    exact Ne.symm (Column.ne_directory stored.column archive.cache)
  have st : Stamped w.heap old := by
    intro i e me;obtain ⟨val,cert,x,y,den⟩ := archive.stored i e me
    exact ⟨val,cert,(pureField _ _ (by decide)).trans x,(pureField _ _ (by decide)).trans y,(pureField _ _ (by decide)).trans den⟩
  have oldCol (r) (m : r∈lost) : Column w.heap r := by
    obtain ⟨v,pos,x,den⟩ := support.lostColumns r m
    exact ⟨v,pos,(pureField _ _ (by decide)).trans x,(pureField _ _ (by decide)).trans den⟩
  have link {j flag tag} (rec : NativePartners.Linked s.heap post.loc I.left.toFinset I.right.toFinset flag j tag)
      (a : read w.heap j 2=read s.heap j 2) (b : read w.heap j 3=read s.heap j 3) :
      NativePartners.Linked w.heap post.loc I.left.toFinset I.right.toFinset flag j tag := by
    obtain ⟨x,y,edge,mix,span,one,two⟩ := rec
    exact ⟨x,y,edge,mix,span,a.trans one,b.trans two⟩
  have rayFields (i) (e) (me : e∈old i) (f : Fin 9) (h : f=2 ∨ f=3) : read w.heap e.addr f=read s.heap e.addr f := by
    apply write _ _ (.inl ?_) (.inr (by rcases h with rfl|rfl <;> decide))
    intro g z mz hit
    have ev : directed i.2 e∈I.eventSet :=
      (issued_iff ok gp ex i.2 e).mpr ⟨i.1,(archive.correct i).symm.trans (by rw [show old i=some e from me];rfl)⟩
    obtain ⟨earlier,tag,_⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp mz).1
    exact ray_not_finite i.2 e ((congrArg Tagged.tag (support.unique ev earlier ((archive.rayId i e me).symm.trans hit))).trans tag)
  have finiteId (u) (mu : u∈labelled ((J).side (!d)).toFinset lost) : u.1=addr u.2 := by
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mu;exact support.located r mr
  have finitePartners (u) (mu : u∈labelled ((J).side (!d)).toFinset lost) :
      NativePartners.Linked w.heap post.loc I.left.toFinset I.right.toFinset false u.1 u.2 := by
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mu
    exact link (support.oldRows r mr) (oldFields r mr 2 (by decide)) (oldFields r mr 3 (by decide))
  have goneLinks (j) (m : j∈addresses lost) : read w.heap j 4=read s.heap j 4 := by
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m;exact oldFields r mr 4 (by decide)
  have inc (x) (mx : x∈(J).points) := (write (post.loc x) 5 (.inl (archive.reservedRows _ (.active x mx)).2.2) (.inl (archive.separate x (.inr mx)))).trans (archive.incoming x mx)
  obtain ⟨u,tmp,now,registered,size,correct,prepared,scheduled,rays,requests_,apart,between,birthRay,lo,hi,published,reads,live,cover,ports⟩ :=
    ent.register_entry ok legal gp gp' ex ex' delta old archive.correct w extra dir preserved
      (fun j m => ⟨keys ▸ (archive.reservedRows j m).1,(archive.reservedRows j m).2.1⟩) ((regs _ (by decide)).trans archive.port)
      (fun i => (dirFields _).trans (archive.cache i)) (fun i => (dirFields _).trans (archive.table i))
      st (regs _ (by decide)) goneLinks oldCol addr support.unique finiteId archive.rayId archive.rooms finitePartners
      (fun i e me => link (archive.partners i e me) (rayFields i e me 2 (.inl rfl)) (rayFields i e me 3 (.inr rfl)))
      qs queue (stream_fields support.stream pureField) origin inc
  have restored : EndpointIndex.Image u.heap I room addr (I.eventSet \ EventIndex.removeTags I (J) p) := by
    apply index.frame
    intro q mq g
    have slot := archive.reservedRows _ (.slot q false)
    exact reads _ (keys ▸ slot.1) _ (.inl slot.2.1) (.inr (by cases g <;> decide))
      (.inl (fun x mx => Ne.symm (archive.separate x (.inl (post.guards.publicCut ▸ List.mem_append_right _ (.tail _ (List.mem_of_head? mx)))) q mq)))
  have total := Routine.seq_runs (low 5) ((SupportSeek.finitePhase d).bank_runs extra run) registered
  have size_eq : w.size=s.size := congrArg Finset.card keys
  refine ⟨u,tmp,qs,now,total.mono (by omega) (by omega),by omega,prepared,scheduled,correct,rays,requests_,restored,apart,between,(keys ▸ birthRay),lo,hi,published,origin,
    fun j mj => live _ (keys ▸ mj),fun j mj off => cover j mj (keys ▸ off),
    fun j mj f a b c h k => (reads j (keys ▸ mj) f a h k).trans (write j f b c),?_⟩
  intro j mj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mj
  rcases mj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (ports _ (by decide)).trans (regs _ (by decide))

end DCH.Merger.Physical.PaperReplace
