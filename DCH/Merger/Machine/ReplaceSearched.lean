module

public import DCH.Merger.Machine.ReplaceDispatchQueue

/-! Drain the finite queue, the four rays and the possible gap on the
same heap, then release bypasses, pivot records and retired events. The
record of the three search phases refers to these actual heaps. -/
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

variable {s u : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
  {arg : ent.DispatchInput s dir addr old lost born}
local notation "context_" => ent.scheduledContext old lost
local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc

def drainQueue (d : Bool) : Routine Width F :=
  .seq 5 (.seq 5 (RepairBatch.replacement 4) (liftRoutine (Rooms.retireRooms d))) (liftRoutine releaseRetired)

def discarded (post : SplicePost was t I d p L root l r A B es xs slots) (prior : Point→Bool→ℕ) (gone : List ℕ) :=
  bankIds post.bank++post.retiredRows prior++gone

structure BridgeEntry.DispatchInput.Result.Drained (run : arg.Result u qs now) (y : Mem) : Prop where
  history : ∃h₁ h₂ h₃ fs rs job,History (context_) (J) u.heap h₁ qs fs ∧ Results (context_) I (J) p now h₁ h₂ allRays rs ∧
    GapResult (context_) I (J) post.guards.right h₂ h₃ job ∧ y.heap=eraseAll h₃ (discarded post prior (context_).retiredIds)
  live : y.heap.keys=u.heap.keys \ (discarded post prior (context_).retiredIds).toFinset
  size : y.size+(I.eventSet \ (J).eventSet).card+5+(bankIds post.bank).length=u.size
  ports : ∀i : Reg,i∈[1,2,3,5,16,17,19,38,72] → y.reg i=u.reg i
  fields : ∀i∈active,∀f : Fin 9,f≠5 → f≠7 → read y.heap i f=read t.heap i f
  incoming : Incoming y.heap (J) post.loc
  clear : HiddenClear y.heap (J) post.loc

def drainBudget (I : Inputs) (sel : Finset Point) (csp n : ℕ) :=
  fixedCost 4+(2*n+20)*perTicket 4+(2*n+21)*searchCost 0+
    (bridgePotential I sel csp+n*(csp+4)+16)*potentialScale+190

theorem BridgeEntry.DispatchInput.Result.drain (run : arg.Result u qs now) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (prev : Incoming was I (locate es)) (hidden : HiddenClear was I (locate es))
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    (layout : RetirementLayout post prior room) (sel next : Finset Point) (keep : PreservesSelections I (J) sel next)
    (csp : ℕ) (inner : Reg→Word) (outer : Fin (R+R)→Word) :
    ∃(y : Mem) (hi : Reg→Word) (tmp : Fin (R+R)→Word) (k : ℕ),
      (drainQueue d).Runs ((u.extend inner).extend outer) ((y.extend hi).extend tmp) k u.size ∧ run.Drained y ∧
      k+bridgePotential (J) next csp*potentialScale≤drainBudget I sel csp L.length := by
  have lo : (context_).lo.map Cell.point=post.guards.left.getLast? := by
    change (post.guards.left.getLast?.map ent.oldCell).map Cell.point=_
    cases post.guards.left.getLast? <;> rfl
  have hi : (context_).hi.map Cell.point=post.guards.right.head? := by
    change (post.guards.right.head?.map ent.oldCell).map Cell.point=_
    cases post.guards.right.head? <;> rfl
  obtain ⟨w,h,b,k,h₁,h₂,h₃,fs,rs,job,search,incoming,hidden',fin,ray,last,free,keys,kept,payment⟩ :=
    ent.search_batch table legal gone gp gp' ex ex' prev hidden (W:=context_) rfl rfl rfl lo hi u inner outer run.queue run.layout run.prep
      old now arg.archive.correct run.current dir run.rayLayout run.between run.rays run.requests_
      ((run.ports _ (by decide)).trans post.retiring.1) run.reset sel next keep csp
  have issued (q) (m : q∈qs) := requested_current (run.queue.issued q m)
  obtain ⟨z,release,removed,size,regs',_⟩ := ent.retire_batch layout legal gp' ex' rfl fin ray last issued
    (fun q m => (run.ticketPrivate q m).2) (fun i r m => (run.rayPrivate i r m).2) run.pivot run.mate run.live free keys
    ((kept _ (by decide)).trans (run.ports _ (by decide))) ((kept _ (by decide)).trans (run.ports _ (by decide)))
  have port (i : Reg) (mi : i∈[1,2,3,5,16,17,19,38,42,46,72]) : z.reg i=u.reg i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mi
    rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (regs' _ (by decide)).trans (kept _ (by decide))
  have alive (i) (mi : i∈s.heap.keys) (nb : i∉bankIds post.bank) (np : i∉post.retiredRows prior) : i∈z.heap.keys := by
    rw [removed,eraseAll_keys,keys]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨run.keys i mi,fun m => nb (List.mem_toFinset.mp m)⟩,
      fun m => np (List.mem_toFinset.mp m)⟩
  have links (i) (mi : i∈(context_).retiredIds) : read z.heap i 4=read u.heap i 4 := by
    obtain ⟨pub,np,_,_⟩ := arg.rows.retired_outside layout arg.archive arg.support run.prep mi
    have nb : i∉bankIds post.bank := fun m => pub (.inr (.inr m))
    have frame := batch_frame fin ray last legal.result gp' ex' issued i 4 (.inr (by decide)) (.inr (by decide)) (.inr (by decide))
    exact Eq.trans (b:=read h₃ i 4) (by simp [removed,free,FingerTree.Code.read,eraseAll_lookup,np,nb]) frame
  obtain ⟨y,release',erased,sz,_,_,held⟩ := arg.rows.release_after table.legal legal gp gp' ex ex' layout arg.archive arg.support run.prep z
    (fun i mi => port i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at mi;rcases mi with rfl|rfl|rfl <;> decide)) links alive
  have banks : (bankIds post.bank).toFinset⊆u.heap.keys := saved_bank_live run.prep.scene.saved
  have card := Finset.card_sdiff_add_card_eq_card banks
  rw [←keys,List.toFinset_card_of_nodup post.bypasses.1] at card
  change w.size+_=u.size at card
  have full := Routine.seq_runs (5 : Fin Width) (Routine.seq_runs (5 : Fin Width) search (lift_routine release h b))
    (lift_routine release' h b)
  have fields := ent.batch_fields table legal gp' ex' rfl fin ray last issued (fun q m => (run.ticketPrivate q m).1)
    (fun i r m => (run.rayPrivate i r m).1) run.source free
  have off := post.released_rows table atlas arcs private_
  have unchanged (i) (mi : i∈active) (f) : read y.heap i f=read w.heap i f := by
    have ne : i∉(context_).retiredIds := fun m => (arg.rows.retired_outside layout arg.archive arg.support run.prep m).1 (.inl mi)
    have stay : i∉post.retiredRows prior := off i mi
    simp [erased,removed,FingerTree.Code.read,eraseAll_lookup,stay,ne]
  have pub (x) (mx : x∈(J).points) : read y.heap (post.loc x) 5=read w.heap (post.loc x) 5 :=
    unchanged _ (active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem (post.coord_of_point mx)))))) 5
  refine ⟨y,h,b,k+1+17+1+171,full.mono le_rfl (by omega),⟨⟨h₁,h₂,h₃,fs,rs,job,fin,ray,last,?_⟩,?_,
    by omega,?_,fun i m f nf ng => (unchanged i m f).trans (fields i m f nf ng),?_,
    fun q m n => (pub q m).trans (hidden' q m n)⟩,?_⟩
  · rw [erased,removed,free]
    simp [discarded,eraseAll]
  · rw [erased,eraseAll_keys,removed,eraseAll_keys,keys]
    ext i
    simp only [discarded,Finset.mem_sdiff,List.mem_toFinset,List.mem_append,not_or]
    tauto
  · intro i mi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mi
    rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (held _ (by decide)).trans (port _ (by decide))
  · intro q mq
    obtain ⟨e,rd,adj⟩ := incoming q mq
    exact ⟨e,(pub q (upperVertices_subset _ (mem_upperChain.mp mq))).trans rd,adj⟩
  · unfold drainBudget
    rw [show (context_).link=4 from rfl] at payment
    omega

end DCH.Merger.Physical.PaperReplace
