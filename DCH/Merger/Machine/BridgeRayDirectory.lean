module

public import DCH.Merger.Machine.BridgeRayUpdate

/-! Update all four persistent endpoint fingers in the same directory,
on the heap returned by the source splice. The time bound charges only
new cells and the summed decrease of the four directional potentials. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

abbrev Ray := Bool×Bool
def allRays : List Ray := [(false,false),(false,true),(true,false),(true,true)]
def rayField (i : Ray) := fingerField i.1 i.2
def rayWord (xs : Bool→List Cell) (i : Ray) := slotWord xs i.1 i.2

def repaint (dir : ℕ) (xs : Bool→List Cell) : List Ray→Storage→Storage
  | [],h => h
  | i::is,h => repaint dir xs is (setField h dir (rayField i) (rayWord xs i))

def Directory (h : Storage) (dir : ℕ) (xs : Bool→List Cell) :=
  ∀ i : Ray,read h dir (rayField i)=some (rayWord xs i)

theorem field_injective : Function.Injective rayField := by decide

theorem repaint_keys (dir : ℕ) (xs : Bool→List Cell) (is : List Ray) (h : Storage) :
    (repaint dir xs is h).keys=h.keys := by
  induction is generalizing h with
  | nil => rfl
  | cons i is ih => rw [repaint,ih,set_keys]

theorem repaint_slot (dir : ℕ) (xs : Bool→List Cell) (is : List Ray) (h : Storage) (live : dir∈h.keys) (i : Ray) :
    read (repaint dir xs is h) dir (rayField i)=if i∈is then some (rayWord xs i) else read h dir (rayField i) := by
  induction is generalizing h with
  | nil => simp [repaint]
  | cons j js ih =>
    rw [repaint,ih _ (by rwa [set_keys]),set_read live]
    by_cases tail_ : i∈js <;> by_cases eq : i=j <;> simp_all [field_injective.eq_iff]

theorem repaint_frame (dir : ℕ) (xs : Bool→List Cell) (is : List Ray) (h : Storage) (a : ℕ) (away : a≠dir) :
    (repaint dir xs is h).lookup a=h.lookup a := by
  induction is generalizing h with
  | nil => rfl
  | cons j js ih =>
    rw [repaint,ih]
    unfold setField;split; rfl;simp [Finmap.lookup_insert_of_ne,away]

def pass (step : Bool→Bool→Routine R F) : List Ray→Routine R F
  | [] => .skip R F
  | i::is => .seq 5 (step i.1 i.2) (pass step is)

def costList (step : Ray→ℕ) : List Ray→ℕ
  | [] => 1
  | i::is => step i+1+costList step is

def totalCredit (I : Inputs) (is : List Ray) := (is.map (fun i => storedCredit I i.1 i.2)).sum

theorem update_pass (e : Edit) {I : Inputs} {L : List Point} (valid : e.Valid I L)
    (legal : LegalReplace I e.owner e.pivot.point L)
    (gp : GeneralPosition (I.replace e.owner e.pivot.point L).points) (ex : exclusive (I.replace e.owner e.pivot.point L))
    (is : List Ray) (distinct : is.Nodup) (s : Mem) (roots : Bool→ℕ) (dir : ℕ) (ready : Ready e roots dir s)
    (remaining : ∀ i∈is,read s.heap dir (rayField i)=some (rayWord e.before i)) :
    let J := I.replace e.owner e.pivot.point L
    ∃ t k,(pass (fixRay e.owner) is).Runs s t k s.size ∧
      k+totalCredit J is≤costList (fun i => fixCost i.1 i.2 L.length) is+totalCredit I is ∧
      t.heap=repaint dir e.after_ is s.heap ∧ Ready e roots dir t ∧ ∀ i,repairSafe i → t.reg i=s.reg i := by
  induction is generalizing s with
  | nil => exact ⟨s,1,(Routine.skip_runs s).mono (by decide) le_rfl,by simp [costList,totalCredit],rfl,ready,fun _ _ => rfl⟩
  | cons i is ih =>
    have old := remaining i List.mem_cons_self
    have live := Finmap.mem_of_lookup_eq_some (fetch old).choose_spec.1
    obtain ⟨u,k,act,pay,heap,_,_,frame_⟩ := update_one e valid legal gp ex i.1 i.2 s roots dir ready old
    have next := ready.after_write live heap frame_
    have rem_ (j : Ray) (m : j∈is) : read u.heap dir (rayField j)=some (rayWord e.before j) := by
      have ne : rayField j≠rayField i := fun eq => (List.nodup_cons.mp distinct).1 (field_injective eq ▸ m)
      rw [heap,set_read live];simp only [rayField] at ne ⊢;simp only [ne,and_false,ite_false];exact remaining j (.tail _ m)
    obtain ⟨t,n,rest,cost,mem,done_,regs⟩ := ih (List.nodup_cons.mp distinct).2 u next rem_
    have size : u.size=s.size := by change u.heap.keys.card=s.heap.keys.card;rw [heap,set_keys]
    have go := Routine.seq_runs 5 act rest
    refine ⟨t,_,go.mono le_rfl (by simp [size]),?_,?_,done_,fun j h => (regs j h).trans (frame_ j h)⟩
    · simp only [totalCredit,List.map_cons,List.sum_cons,costList] at cost ⊢;omega
    · rw [mem,repaint,heap];rfl

def repairDirectory (d : Bool) := pass (fixRay d) allRays
def rayPotential (I : Inputs) := totalCredit I allRays

theorem repair_directory (e : Edit) {I : Inputs} {L : List Point} (valid : e.Valid I L)
    (legal : LegalReplace I e.owner e.pivot.point L)
    (gp : GeneralPosition (I.replace e.owner e.pivot.point L).points) (ex : exclusive (I.replace e.owner e.pivot.point L))
    (s : Mem) (roots : Bool→ℕ) (dir : ℕ) (ready : Ready e roots dir s) (old : Directory s.heap dir e.before) :
    let J := I.replace e.owner e.pivot.point L
    ∃ t k,(repairDirectory e.owner).Runs s t k s.size ∧
      k+rayPotential J≤costList (fun i => fixCost i.1 i.2 L.length) allRays+rayPotential I ∧
      Directory t.heap dir e.after_ ∧ Ready e roots dir t ∧ t.heap.keys=s.heap.keys ∧
      (∀ a,a≠dir → t.heap.lookup a=s.heap.lookup a) ∧ ∀ i,repairSafe i → t.reg i=s.reg i := by
  obtain ⟨t,k,go,pay,heap,next,regs⟩ := update_pass e valid legal gp ex allRays (by decide) s roots dir ready (fun i _ => old i)
  have live := Finmap.mem_of_lookup_eq_some (fetch (old (false,false))).choose_spec.1
  refine ⟨t,k,go,pay,?_,next,heap ▸ repaint_keys ..,fun a h => heap ▸ repaint_frame dir _ allRays s.heap a h,regs⟩
  intro i
  have mem : i∈allRays := by obtain ⟨g,left⟩ := i;cases g <;> cases left <;> decide
  rw [heap,repaint_slot _ _ _ _ live,ite_eq_left mem]

end DCH.Merger.Physical.BridgeCode.RayScan
