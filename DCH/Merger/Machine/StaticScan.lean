module

public import DCH.Merger.Machine.ScanStack
import Mathlib.Tactic

/-! The full static stack scan, including the cost of every pop and
the final null test. Geometric duplicates share no identity requirement
on their base records. The list cells themselves have distinct addresses. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.ScanMachine
open PointerMachine FingerTree.Code FingerTree.Code.Flow

def roll : List Cell → List Cell → List Cell × ℕ
  | [],old => (old,0)
  | p::ps,old =>
    let (stack,n) := roll ps (push p old)
    (stack,(Scan.push p.point (old.map Cell.point)).2+n)

theorem roll_subset (xs old : List Cell) : (roll xs old).1 ⊆ xs++old := by
  induction xs generalizing old with
  | nil => simp [roll]
  | cons p ps ih =>
    intro q h
    rcases List.mem_append.mp (ih _ h) with pending | kept
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ pending)
    · rcases List.mem_cons.mp (push_sub p old kept) with eq | prior
      · exact eq ▸ List.mem_cons_self
      · exact List.mem_append_right _ prior

theorem roll_append (xs ys old : List Cell) :
    roll (xs++ys) old = let a := roll xs old; let b := roll ys a.1; (b.1,a.2+b.2) := by
  induction xs generalizing old with
  | nil => simp [roll]
  | cons p ps ih => simp [roll,ih,Nat.add_assoc]

theorem roll_reverse (xs : List Cell) :
    ((roll xs.reverse []).1.map Cell.point,(roll xs.reverse []).2) = Scan.build (xs.map Cell.point) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.reverse_cons,roll_append,roll,List.map_cons,Scan.build,push_points]
    rw [←ih]
    simp

def Apart (xs stack : List Cell) := ∀ p ∈ xs, p.addr ∉ stack.map Cell.addr

theorem walk_framed (xs old : List Cell) (m : Memory) (s : Chain m.heap 6 xs) (c : Chain m.heap 5 old)
    (cur : m.regs 0 = head xs) (up : m.regs 1 = head old) (null : m.regs 2 = .nil)
    (uniq : (xs.map Cell.addr).Nodup) (apart : Apart xs old) : ∃ z,
      Run 0 9 m z (xs.length + 24*(roll xs old).2+1) ∧ Preserves m.heap z.heap 5 ∧
      z.regs 1 = head (roll xs old).1 ∧ Chain z.heap 5 (roll xs old).1 ∧
      ∀ i,i∉xs.map Cell.addr → z.heap.lookup i=m.heap.lookup i := by
  induction xs generalizing old m with
  | nil =>
    have seg := block blocks (b:=0) (dst:=9) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cur,head,null])
    exact ⟨m,by simpa [blocks,roll] using seg,.refl _ _,up,c,fun _ _ => rfl⟩
  | cons p ps ih =>
    have start := block blocks (b:=0) (dst:=1) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cur,head,null])
    obtain ⟨n,one⟩ := push_run p ps old m s c cur up null (apart _ List.mem_cons_self)
    have input := one.frame.chain (by decide) (by decide) (by decide : (6 : Fin 9) ≠ 5) s.tail
    obtain ⟨new_,un⟩ := List.nodup_cons.mp uniq
    have dis : Apart ps (push p old) := by
      intro q hq mem
      obtain ⟨a,ha,same⟩ := List.mem_map.mp mem
      rcases List.mem_cons.mp (push_sub p old ha) with rfl | kept
      · exact new_ (same ▸ List.mem_map_of_mem hq)
      · exact apart q (.tail _ hq) (same ▸ List.mem_map_of_mem kept)
    obtain ⟨z,run,frame,last,chain,elsewhere⟩ := ih _ n input one.stack one.pending one.top one.null un dis
    have trace := compose (compose (show Run 0 1 m m 1 by simpa [blocks] using start) one.trace rfl) run one.frame.1.symm
    exact ⟨z,by simpa [roll,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using trace,
      one.frame.trans frame,last,chain,fun i hi => (elsewhere _ (fun mem => hi (.tail _ mem))).trans
        (one.outside _ (fun eq => hi (List.mem_cons.mpr (.inl eq))))⟩

theorem walk (xs old : List Cell) (m : Memory) (s : Chain m.heap 6 xs) (c : Chain m.heap 5 old)
    (cur : m.regs 0 = head xs) (up : m.regs 1 = head old) (null : m.regs 2 = .nil)
    (uniq : (xs.map Cell.addr).Nodup) (apart : Apart xs old) : ∃ z,
      Run 0 9 m z (xs.length + 24*(roll xs old).2+1) ∧ Preserves m.heap z.heap 5 ∧
      z.regs 1 = head (roll xs old).1 ∧ Chain z.heap 5 (roll xs old).1 := by
  obtain ⟨n,run,frame,top,chain,_⟩ := walk_framed xs old m s c cur up null uniq apart
  exact ⟨n,run,frame,top,chain⟩

theorem scan_sorted (xs : List Cell) (m : Memory) (source : Chain m.heap 6 xs.reverse)
    (cur : m.regs 0=head xs.reverse) (up : m.regs 1=.nil) (null : m.regs 2=.nil)
    (uniq : (xs.map Cell.addr).Nodup) (ord : (xs.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1)) :
    ∃ n : Memory, ∃ c : (machine blocks).Call (At 0 m) (At 9 n), ∃ out : List Cell,
      c.time ≤ 49*xs.length+1 ∧ c.space ≤ m.heap.keys.card ∧ Preserves m.heap n.heap 5 ∧
      n.regs 1=head out ∧ Chain n.heap 5 out ∧ out.map Cell.point=UpperChain (xs.map Cell.point).toFinset := by
  obtain ⟨n,run,frame,top,chain⟩ := walk xs.reverse [] m source trivial cur up null
    (by simpa [List.map_reverse] using uniq) (by simp [Apart])
  obtain ⟨c,t,space⟩ := run.call (halt blocks (b:=9) rfl rfl n)
  have same := roll_reverse xs
  have alg := congrArg Prod.fst same
  have cnt := congrArg Prod.snd same
  have bound := Scan.visits_le (xs.map Cell.point)
  simp only [List.length_map] at bound
  refine ⟨n,c,_,?_,space,frame,top,chain,alg.trans (Scan.build_correct ord)⟩
  change (roll xs.reverse []).2 = _ at cnt
  rw [List.length_reverse,cnt] at t
  omega

end DCH.Merger.Physical.ScanMachine
