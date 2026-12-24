module

public import DCH.Merger.Machine.BridgeIncidentEdit

/-! The old and new directional worklists run as two finite phases of
replacement. The number of index operations is bounded by the actual
tagged event delta and independent of the full table size. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.EventIndex
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

def memberAddresses (dest : Tagged → ℕ) (cs : List (ℕ × Tagged)) :=
  cs.map (fun q => (q.1,dest q.2))

private theorem deleted_preserves {cs : List (ℕ × ℕ)} {j : ℕ} (off : j ∉ cs.map Prod.fst)
    (rows : ℕ → Finset ℕ) (a : ℕ) : j ∈ deleted rows cs a ↔ j ∈ rows a := by
  induction cs generalizing rows with
  | nil => rfl
  | cons q cs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    rw [show deleted rows (q :: cs) = deleted (Function.update rows q.2 ((rows q.2).erase q.1)) cs from rfl,ih off.2]
    by_cases e : a=q.2 <;> simp [e,Function.update_of_ne,off.1]

private theorem deleted_subset (cs : List (ℕ × ℕ)) (rows : ℕ → Finset ℕ) (a : ℕ) :
    deleted rows cs a ⊆ rows a := by
  induction cs generalizing rows with
  | nil => exact fun _ h => h
  | cons q cs ih =>
    apply (ih _).trans
    by_cases e : a=q.2
    · subst a; simpa using Finset.erase_subset q.1 (rows q.2)
    · simp [Function.update_of_ne e]

private theorem inserted_preserves {cs : List (ℕ × Tagged)} {j : ℕ} (off : j ∉ cs.map Prod.fst)
    (rows : ℕ → Finset ℕ) (dest : Tagged → ℕ) (a : ℕ) : j ∈ inserted rows dest cs a ↔ j ∈ rows a := by
  induction cs generalizing rows with
  | nil => rfl
  | cons q cs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    rw [show inserted rows dest (q :: cs) = inserted (Function.update rows (dest q.2) (insert q.1 (rows (dest q.2)))) dest cs from rfl,ih off.2]
    by_cases e : a=dest q.2 <;> simp [e,Function.update_of_ne,off.1]

private theorem length_bound (xs : List (ℕ × Tagged)) (tags : Finset Tagged)
    (nd : (xs.map Prod.snd).Nodup) (inside : ∀ q ∈ xs, q.2 ∈ tags) : xs.length ≤ tags.card := by
  have sub : (xs.map Prod.snd).toFinset ⊆ tags := by
    intro z hz
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact inside q m
  simpa [List.toFinset_card_of_nodup nd] using Finset.card_le_card sub

def dropBoth (f : Fin 9) : Routine R 10 :=
  .seq 5 (dropRows false f) (.seq 5 ((assign (.copy 38 36) : WideCode).code 5) (dropRows true f))

/-- Retire the old rows designated by certificate repair. Both worklists
are read on their supplied ordinary link field. The 677-instruction bound
covers the two passes together. -/
theorem retirement_phase {I : Inputs} {d p L} (ok : I.Legal) (edit : LegalReplace I d p L)
    (oldGP : GeneralPosition I.points) (gp : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L))
    {h idx owners rows} (valid : Represents h idx owners rows) (capacity : ∀ a ∈ owners, (rows a).card ≤ 6)
    (dest : Tagged → ℕ) (fs bs : List (ℕ × Tagged)) (f : Fin 9)
    (addresses : ((fs ++ bs).map Prod.fst).Nodup) (tags : ((fs ++ bs).map Prod.snd).Nodup)
    (retired : ∀ q ∈ fs ++ bs, q.2 ∈ removeTags I (I.replace d p L) p)
    (ports : ∀ (rev : Bool), ∀ q ∈ (if rev then bs else fs), dest q.2 ∈ owners ∧ q.1 ∈ rows (dest q.2) ∧
      read h q.1 (rightField rev) = some (.ptr (dest q.2)))
    (forward : Links h f (fs.map Prod.fst) .nil) (backward : Links h f (bs.map Prod.fst) .nil)
    (s : WideMem) (hp : s.heap = place h idx) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (start : s.reg 36 = nextAt (fs.map Prod.fst) .nil) (saved : s.reg 38 = nextAt (bs.map Prod.fst) .nil) :
    ∃ t ix, (dropBoth f).Runs s t 677 s.size ∧ t.heap=place h ix ∧
      Represents h ix owners (deleted rows (memberAddresses dest (fs++bs))) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → k ≠ 36 → k ≠ 37 → t.reg k=s.reg k := by
  let a := memberAddresses dest fs
  let b := memberAddresses dest bs
  have ma : a.map Prod.fst=fs.map Prod.fst := by simp [a,memberAddresses,List.map_map,Function.comp_def]
  have mb : b.map Prod.fst=bs.map Prod.fst := by simp [b,memberAddresses,List.map_map,Function.comp_def]
  have nd := List.nodup_append.mp (List.map_append ▸ addresses)
  have work (rev : Bool) : ∀ q ∈ memberAddresses dest (if rev then bs else fs), q.2 ∈ owners ∧
      q.1 ∈ rows q.2 ∧ read h q.1 (rightField rev)=some (.ptr q.2) := by
    intro q m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact ports rev x hx
  obtain ⟨u,ix,first,heap,rep,regs⟩ := retire_worklist false f a s idx hp valid capacity (work false)
    (ma ▸ nd.1) (ma ▸ forward) (ma ▸ start) null zero
  let v := u.put 36 (u.reg 38)
  have cp : (assign (.copy 38 36) : WideCode).exec u=some v := rfl
  have work' (q) (m : q∈b) : q.2 ∈ owners ∧ q.1 ∈ deleted rows a q.2 ∧ read h q.1 (rightField true)=some (.ptr q.2) := by
    obtain ⟨root,member,read_⟩ := work true q m
    have off : q.1 ∉ a.map Prod.fst := fun hx => nd.2.2 q.1 (ma ▸ hx) q.1 (mb ▸ List.mem_map_of_mem (f := Prod.fst) m) rfl
    exact ⟨root,(deleted_preserves off rows q.2).mpr member,read_⟩
  obtain ⟨t,iy,last,final,done_,post⟩ := retire_worklist true f b v ix heap rep
    (fun key owner => (Finset.card_le_card (deleted_subset a rows key)).trans (capacity key owner))
    work' (mb ▸ nd.2.1) (mb ▸ backward)
    (show v.reg 36 = nextAt (b.map Prod.fst) .nil by simp [v,Store.put,mb,(regs 38 (by decide) (by decide) (by decide) (by decide)).trans saved])
    ((regs 5 (by decide) (by decide) (by decide) (by decide)).trans null)
    ((regs 19 (by decide) (by decide) (by decide) (by decide)).trans zero)
  have run := Routine.seq_runs 5 first (Routine.seq_runs 5 (Script.sound _ 5 cp).1 last)
  have bound := (length_bound _ _ tags retired).trans (replacement_delta ok edit oldGP gp ex ex').1
  simp only [List.length_append] at bound
  have sz : u.size=s.size := by simp [Store.size,heap,hp,place]
  refine ⟨t,iy,run.mono ?_ (by change max s.size (max u.size u.size) ≤ s.size; simp [sz]),final,?_,
    fun k m n o p => (post k m n o p).trans ((Function.update_of_ne o ..).trans (regs k m n o p))⟩
  · change 37*a.length+4 + 1 + (1+1+(37*b.length+4)) ≤ 677
    simp [a,b,memberAddresses]
    omega
  · simpa [deleted,memberAddresses,List.foldl_append,a,b] using done_

/-- Publish the two streams of partner assignments produced by repair.
Unchanged rows need no visit in either directional sweep. -/
theorem enrollment_phase {I : Inputs} {d p L} (ok : I.Legal) (edit : LegalReplace I d p L)
    (oldGP : GeneralPosition I.points) (gp : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L))
    {h idx owners rows} (valid : Represents h idx owners rows) (dest : Tagged → ℕ) (fs bs : List (ℕ × Tagged))
    (addresses : ((fs ++ bs).map Prod.fst).Nodup) (tags : ((fs ++ bs).map Prod.snd).Nodup)
    (issued : ∀ q ∈ fs++bs, q.2 ∈ requests I (I.replace d p L) p)
    (work : ∀ (rev : Bool), ∀ q ∈ (if rev then bs else fs), dest q.2 ∈ owners ∧ q.1 ∈ h.keys ∧ q.1 ∉ owners ∧
        (∀ a ∈ owners, q.1 ∉ rows a) ∧ read h q.1 (rightField rev) = some (.ptr (dest q.2)))
    (front : Incidence.Stream h (EventPacket.slots false fs)) (back : Incidence.Stream h (EventPacket.slots true bs))
    (s : WideMem) (hp : s.heap = place h idx) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (start : s.reg 36 = Incidence.head (EventPacket.slots false fs))
    (saved : s.reg 38 = Incidence.head (EventPacket.slots true bs)) :
    ∃ t, buildBoth.Runs s t (36*L.length+371) s.size ∧ t.heap=place h (extendIndex idx dest (fs++bs)) ∧
      Represents h (extendIndex idx dest (fs++bs)) owners (inserted rows dest (fs++bs)) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → k ≠ 36 → k ≠ 37 → t.reg k=s.reg k := by
  have nd := List.nodup_append.mp (List.map_append ▸ addresses)
  obtain ⟨u,first,heap,rep,regs⟩ := enroll_worklist false valid dest fs nd.1 (work false) front s hp null zero start
  let v := u.put 36 (u.reg 38)
  have cp : (assign (.copy 38 36) : WideCode).exec u=some v := rfl
  have work' (q) (m : q∈bs) := work true q m
  obtain ⟨t,last,final,done_,post⟩ := enroll_worklist true rep dest bs nd.2.1 (fun q m => by
    obtain ⟨owner,live,ext,off,rd⟩ := work' q m
    have outside : q.1 ∉ fs.map Prod.fst := fun hx => nd.2.2 q.1 hx q.1 (List.mem_map_of_mem (f := Prod.fst) m) rfl
    exact ⟨owner,live,ext,fun key hk member => off key hk ((inserted_preserves outside rows dest key).mp member),rd⟩)
    back v heap ((regs 5 (by decide) (by decide) (by decide) (by decide)).trans null)
    ((regs 19 (by decide) (by decide) (by decide) (by decide)).trans zero)
    (show v.reg 36 = _ by simp [v,Store.put,(regs 38 (by decide) (by decide) (by decide) (by decide)).trans saved])
  have run := Routine.seq_runs 5 first (Routine.seq_runs 5 (Script.sound _ 5 cp).1 last)
  have bound := (length_bound _ _ tags issued).trans (requests_card ok edit oldGP gp ex ex')
  simp only [List.length_append] at bound
  have sz : u.size=s.size := by simp [Store.size,heap,hp,place]
  exact ⟨t,run.mono (by change 18*fs.length+4+1+(1+1+(18*bs.length+4)) ≤ _;omega)
    (by change max s.size (max u.size u.size) ≤ s.size; simp [sz]),
    by simpa [extendIndex,List.foldl_append] using final,by simpa [extendIndex,inserted,List.foldl_append] using done_,
    fun k a b c d => (post k a b c d).trans ((Function.update_of_ne c ..).trans (regs k a b c d))⟩

end DCH.Merger.Physical.BridgeCode.EventIndex
