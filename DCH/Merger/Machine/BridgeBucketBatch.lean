module

public import DCH.Merger.Machine.BridgeBucketTables

/-! Update the reverse incidence lists by traversing only the addressed
event delta. Old queues may use an ordinary scratch link, so that the
index field can be changed even while its old entries are in use. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.EventIndex
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

def removeTags (I J : Inputs) (p : Point) := (I.eventSet \ J.eventSet) ∪ incident I p

theorem untouched_sets (I J : Inputs) (p : Point) :
    I.eventSet \ removeTags I J p = J.eventSet \ requests I J p := by
  rw [requests_incident]
  ext z
  by_cases old : z ∈ I.eventSet <;> by_cases new_ : z ∈ J.eventSet <;> by_cases incident_ : z ∈ incident I p <;>
    simp_all [removeTags,incident]

theorem replacement_delta {I : Inputs} {d p L} (ok : I.Legal) (edit : LegalReplace I d p L)
    (oldGP : GeneralPosition I.points) (gp : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) :
    let J := I.replace d p L
    (removeTags I J p).card ≤ 18 ∧ (requests I J p).card ≤ 2*L.length+20 ∧
    ∀ z ∈ I.eventSet \ removeTags I J p, RequestQueue.partner I z = RequestQueue.partner J z := by
  let J := I.replace d p L
  have damage := edit.tagged_damage ok oldGP gp ex ex'
  have size := (Finset.card_union_le (I.eventSet \ J.eventSet) (incident I p)).trans (Nat.add_le_add damage.1 (incident_card ok oldGP ex p))
  refine ⟨size,requests_card ok edit oldGP gp ex ex',?_⟩
  intro z hz
  obtain ⟨was,off⟩ := Finset.mem_sdiff.mp hz
  have hj := Finset.mem_sdiff.mp (untouched_sets I J p ▸ hz)
  have before := RequestQueue.partner_spec ok oldGP ex was
  have after_ := RequestQueue.partner_spec edit.result gp ex' hj.1
  have away (hit : (RequestQueue.partner I z).1 = p ∨ (RequestQueue.partner I z).2 = p) : False :=
    off (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨was,_,before,hit⟩))
  exact (surviving_edge_same_partner edit.union_shrinks before.1
    (retains_input (upperVertices_subset _ before.1.1) (fun e => away (.inl e)))
    (retains_input (upperVertices_subset _ before.1.2.1) (fun e => away (.inr e)))
    after_.1 z.tag before.2.1 after_.2.1).symm

def deleted (rows : ℕ → Finset ℕ) (cs : List (ℕ × ℕ)) :=
  cs.foldl (fun rs q => Function.update rs q.2 ((rs q.2).erase q.1)) rows

def nextDelete (f : Fin 9) : WideCode := .seq (load 36 (Fin.castAdd 1 f) 36) check
def dropLoop (rev : Bool) (f : Fin 9) : Routine R 10 :=
  .repeatWhile (.less 19 37) 5 (.seq 5 (removeAt rev) ((nextDelete f).code 5))
def dropRows (rev : Bool) (f : Fin 9) : Routine R 10 := .seq 5 (check.code 5) (dropLoop rev f)

private theorem next_delete (f : Fin 9) (s : WideMem) {h idx i nxt} (hp : s.heap = place h idx)
    (atRow : s.reg 36 = .ptr i) (rd : read h i f = some nxt) (null : s.reg 5 = .nil) :
    (nextDelete f).exec s = some ((s.put 36 nxt).put 37 (.scalar (if nxt = .nil then 0 else 1))) := by
  have r := readOld (dst := 36) hp atRow rd
  by_cases eq : nxt = .nil <;> simp [nextDelete,Script.exec,r,check,Comparison.target,Store.put,null,eq,
    set,assign,Atom.exec,Assignment.eval]

private theorem drop_loop (rev : Bool) (f : Fin 9) {h owners} {rows : ℕ → Finset ℕ}
    (cs : List (ℕ × ℕ)) (s : WideMem) (idx : Index) (hp : s.heap = place h idx)
    (valid : Represents h idx owners rows) (cap : ∀ a ∈ owners, (rows a).card ≤ 6)
    (work : ∀ q ∈ cs, q.2 ∈ owners ∧ q.1 ∈ rows q.2 ∧ read h q.1 (rightField rev) = some (.ptr q.2))
    (nd : (cs.map Prod.fst).Nodup) (chain : Links h f (cs.map Prod.fst) .nil)
    (cursor : s.reg 36 = nextAt (cs.map Prod.fst) .nil) (null : s.reg 5 = .nil)
    (zero : s.reg 19 = .scalar 0) (flag : s.reg 37 = .scalar (if s.reg 36 = .nil then 0 else 1)) :
    ∃ t idx', (dropLoop rev f).Runs s t (37*cs.length+1) s.size ∧
      t.heap = place h idx' ∧ Represents h idx' owners (deleted rows cs) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → k ≠ 36 → k ≠ 37 → t.reg k = s.reg k := by
  induction cs generalizing s idx rows with
  | nil =>
    have done_ : (Comparison.less 19 37).target s = some false := by simp [Comparison.target,zero,flag,cursor,nextAt]
    exact ⟨s,idx,by simpa [dropLoop] using Routine.while_done (reg := 5) (body := .seq 5 (removeAt rev) ((nextDelete f).code 5)) done_,
      hp,valid,fun _ _ _ _ _ => rfl⟩
  | cons q cs ih =>
    have here : s.reg 36 = .ptr q.1 := cursor
    have go : (Comparison.less 19 37).target s = some true := by norm_num [Comparison.target,zero,flag,here]
    obtain ⟨root,mem,link⟩ := work q List.mem_cons_self
    obtain ⟨u,ix,remove,heap,rep,regs⟩ := retire_at rev s valid root mem (cap _ root) hp here link
    let rs := Function.update rows q.2 ((rows q.2).erase q.1)
    let tail := nextAt (cs.map Prod.fst) .nil
    let v := (u.put 36 tail).put 37 (.scalar (if tail = .nil then 0 else 1))
    have step : (nextDelete f).exec u = some v := next_delete f u heap ((regs _ (by decide) (by decide)).trans here)
      chain.1 ((regs _ (by decide) (by decide)).trans null)
    have keep {k : Reg} (a : k ≠ 30) (b : k ≠ 31) (c : k ≠ 36) (d : k ≠ 37) : v.reg k = s.reg k :=
      (Function.update_of_ne d ..).trans ((Function.update_of_ne c ..).trans (regs k a b))
    have cap' (a : ℕ) (ha : a ∈ owners) : (rs a).card ≤ 6 := by
      by_cases eq : a=q.2
      · subst a
        simpa [rs] using (Finset.card_le_card (Finset.erase_subset q.1 (rows q.2))).trans (cap _ ha)
      · simpa [rs,Function.update_of_ne eq] using cap a ha
    have work' (x) (hx : x ∈ cs) : x.2 ∈ owners ∧ x.1 ∈ rs x.2 ∧ read h x.1 (rightField rev) = some (.ptr x.2) := by
      obtain ⟨owner,was,rd⟩ := work x (.tail _ hx)
      have ne : x.1 ≠ q.1 := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) hx)
      by_cases eq : x.2=q.2 <;> simp_all [rs,Function.update_of_ne]
    obtain ⟨t,ix',run,endHeap,endRep,frame⟩ := ih v ix heap rep cap' work' (List.nodup_cons.mp nd).2 chain.2
      (show v.reg 36 = tail by simp [v,Store.put]) ((keep (by decide) (by decide) (by decide) (by decide)).trans null)
      ((keep (by decide) (by decide) (by decide) (by decide)).trans zero) (by simp [v,Store.put])
    have sz : u.size = s.size := by simp [Store.size,hp,heap,place]
    have ev := Routine.while_step go (Routine.seq_runs 5 remove (Script.sound _ 5 step).1) run
    exact ⟨t,ix',ev.mono (by simp [nextDelete,Script.cost,load,check,set,assign];omega)
      (by simp [show v.size = u.size from rfl,sz]),endHeap,endRep,
      fun k a b c d => (frame k a b c d).trans (keep a b c d)⟩

/-- Remove every row on a directional worklist. The quoted postcondition
is for *all* handles, including buckets only partly touched by the edit. -/
theorem retire_worklist (rev : Bool) (f : Fin 9) {h owners} {rows : ℕ → Finset ℕ}
    (cs : List (ℕ × ℕ)) (s : WideMem) (idx : Index) (hp : s.heap = place h idx)
    (valid : Represents h idx owners rows) (cap : ∀ a ∈ owners, (rows a).card ≤ 6)
    (work : ∀ q ∈ cs, q.2 ∈ owners ∧ q.1 ∈ rows q.2 ∧ read h q.1 (rightField rev) = some (.ptr q.2))
    (nd : (cs.map Prod.fst).Nodup) (chain : Links h f (cs.map Prod.fst) .nil)
    (cursor : s.reg 36 = nextAt (cs.map Prod.fst) .nil) (null : s.reg 5 = .nil) (zero : s.reg 19 = .scalar 0) :
    ∃ t idx', (dropRows rev f).Runs s t (37*cs.length+4) s.size ∧
      t.heap = place h idx' ∧ Represents h idx' owners (deleted rows cs) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → k ≠ 36 → k ≠ 37 → t.reg k = s.reg k := by
  let u := s.put 37 (.scalar (if s.reg 36 = .nil then 0 else 1))
  have start : check.exec s = some u := by
    by_cases e : s.reg 36 = .nil <;> simp [check,Script.exec,Comparison.target,null,e,set,assign,Atom.exec,Assignment.eval,u]
  obtain ⟨t,ix,run,heap,rep,frame⟩ := drop_loop rev f cs u idx hp valid cap work nd chain cursor null zero
    (by simp [u,Store.put])
  have ev := Routine.seq_runs 5 (Script.sound _ 5 start).1 run
  exact ⟨t,ix,ev.mono (by simp [check,Script.cost,set,assign]; omega)
    (by change max s.size s.size ≤ s.size; simp),heap,rep,
    fun k a b c d => (frame k a b c d).trans (Function.update_of_ne d ..)⟩

def inserted (rows : ℕ → Finset ℕ) (dest : Tagged → ℕ) (cs : List (ℕ × Tagged)) :=
  cs.foldl (fun rs q => Function.update rs (dest q.2) (insert q.1 (rs (dest q.2)))) rows

private theorem represents_inserted {h owners rows idx} (valid : Represents h idx owners rows)
    (dest : Tagged → ℕ) (cs : List (ℕ × Tagged)) (nd : (cs.map Prod.fst).Nodup)
    (work : ∀ q ∈ cs, dest q.2 ∈ owners ∧ q.1 ∈ h.keys ∧ q.1 ∉ owners ∧ ∀ a ∈ owners, q.1 ∉ rows a) :
    Represents h (extendIndex idx dest cs) owners (inserted rows dest cs) := by
  induction cs generalizing idx rows with
  | nil => exact valid
  | cons q cs ih =>
    obtain ⟨root,live,off,fresh⟩ := work q List.mem_cons_self
    apply ih (represents_attach valid root live off fresh) (List.nodup_cons.mp nd).2
    intro x hx
    obtain ⟨owner,xlive,xoff,absent⟩ := work x (.tail _ hx)
    refine ⟨owner,xlive,xoff,?_⟩
    intro a ha
    have ne : x.1 ≠ q.1 := fun e => (List.nodup_cons.mp nd).1 (e ▸ List.mem_map_of_mem (f := Prod.fst) hx)
    by_cases eq : a = dest q.2 <;> simp [eq,Function.update_of_ne,ne,absent a ha,absent _ root]

/-- Reuse the creation insertion loop on just the newly assigned rows. -/
theorem enroll_linked (rev : Bool) (link : Fin 9) {h owners rows idx} (valid : Represents h idx owners rows)
    (dest : Tagged → ℕ) (cs : List (ℕ × Tagged)) (nd : (cs.map Prod.fst).Nodup)
    (work : ∀ q ∈ cs, dest q.2 ∈ owners ∧ q.1 ∈ h.keys ∧ q.1 ∉ owners ∧
        (∀ a ∈ owners, q.1 ∉ rows a) ∧ read h q.1 (rightField rev) = some (.ptr (dest q.2)))
    (stream : Links h link (cs.map Prod.fst) .nil) (s : WideMem)
    (hp : s.heap = place h idx) (null : s.reg 5 = .nil) (zero : s.reg 19 = .scalar 0)
    (cursor : s.reg 36 = nextAt (cs.map Prod.fst) .nil) :
    ∃ t, (buildIndex rev link).Runs s t (18*cs.length+4) s.size ∧ t.heap = place h (extendIndex idx dest cs) ∧
      Represents h (extendIndex idx dest cs) owners (inserted rows dest cs) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → k ≠ 36 → k ≠ 37 → t.reg k = s.reg k := by
  have index := represents_inserted valid dest cs nd (fun q m => by
    obtain ⟨root,live,field,fresh,_⟩ := work q m
    exact ⟨root,live,field,fresh⟩)
  obtain ⟨t,run,heap,frame⟩ := initialize_linked rev link h dest cs stream
    (fun q m => ⟨(work q m).2.2.2.2,valid.roots _ (work q m).1⟩) s idx hp null zero cursor
  exact ⟨t,run,heap,index,frame⟩

theorem enroll_worklist (rev : Bool) {h owners rows idx} (valid : Represents h idx owners rows)
    (dest : Tagged → ℕ) (cs : List (ℕ × Tagged)) (nd : (cs.map Prod.fst).Nodup)
    (work : ∀ q ∈ cs, dest q.2 ∈ owners ∧ q.1 ∈ h.keys ∧ q.1 ∉ owners ∧
        (∀ a ∈ owners, q.1 ∉ rows a) ∧ read h q.1 (rightField rev) = some (.ptr (dest q.2)))
    (stream : Incidence.Stream h (EventPacket.slots rev cs)) (s : WideMem)
    (hp : s.heap = place h idx) (null : s.reg 5 = .nil) (zero : s.reg 19 = .scalar 0)
    (cursor : s.reg 36 = Incidence.head (EventPacket.slots rev cs)) :
    ∃ t, (buildIndex rev).Runs s t (18*cs.length+4) s.size ∧ t.heap = place h (extendIndex idx dest cs) ∧
      Represents h (extendIndex idx dest cs) owners (inserted rows dest cs) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → k ≠ 36 → k ≠ 37 → t.reg k = s.reg k := by
  apply enroll_linked rev 1 valid dest cs nd work (stream_links rev cs stream) s hp null zero
  cases cs <;> exact cursor

end DCH.Merger.Physical.BridgeCode.EventIndex
