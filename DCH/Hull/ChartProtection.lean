module

public import DCH.Hull.ChartMutableIndex
public import DCH.Parametric.EpochQueryFields
public import DCH.Machine.ClearRegisters
public import DCH.Machine.Protected
import Mathlib.Tactic

/-! Widen a nested query without losing metadata. Reserve a fresh row
whose pointer is absent from the query's reachable words. The allocator
will always choose larger addresses until that row is released. This also
covers interleaved nested stack allocation and release. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex
open PointerMachine HeapFrame Protection RecordFields FingerTree.Code.Flow
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (Kept)
open VerticalFold (smallPort SmallReply)
open scoped Classical

def Within (A : Finset ℕ) (w : Word) := ∀ i, w=.ptr i → i∈A

/-- Only the query-reachable part of the first four fields must be closed.
In particular, the caller's frame may contain arbitrary data. -/
def Closed (h : Rows 4) (root : Word) :=
  ∃ A : Finset ℕ, A ⊆ h.keys ∧ Within A root ∧
    ∀ i∈A, ∀ row, h.lookup i=some row → ∀ j, Within A (row j)

theorem Closed.empty : Closed ∅ .nil := by
  refine ⟨∅,Finset.empty_subset _,?_,by simp⟩
  intro _ h
  cases h

private theorem guarded {r} {h : Rows 4} {root} (closed : Closed h root)
    (s : Store r 4) (keep : Kept h s.heap) (g : ℕ) (absent : g∉h.keys) (live : g∈s.heap.keys)
    (ports : ∀ i, s.reg i=root ∨ ∀ j, s.reg i≠.ptr j) :
    ∃ D, g∈D ∧ Guard D s := by
  obtain ⟨A,sub,ptr,rows⟩ := closed
  let D := s.heap.keys \ A
  have safe {w} (hw : Within A w) : Avoid D w :=
    fun j hj eq => (Finset.mem_sdiff.mp hj).2 (hw j eq)
  refine ⟨D,Finset.mem_sdiff.mpr ⟨live,fun m => absent (sub m)⟩,
    Finset.sdiff_subset,?_,?_⟩
  · intro i
    rcases ports i with eq|abs_
    · rw [eq];exact safe ptr
    · exact fun j _ => abs_ j
  · intro i row out rd f
    have local_ : i∈A := by
      by_contra miss;exact out (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd,miss⟩)
    obtain ⟨v,rv⟩ := Finmap.mem_iff.mp (sub local_)
    have eq := Option.some.inj ((keep i v rv).symm.trans rd)
    subst row
    exact safe (rows i local_ v rv f)

private theorem guarded_lift {P : Routine R 4} {s t : Store R 4} {k p g D}
    (run : P.Runs s t k p) (e : Extra 2) (blank : ∀i, g < i → e i=fun _ => .nil)
    (bound : g∈D) (ok : Guard D s) :
    (routine P 2).Runs (store e s) (store e t) k p := by
  have lift {a b : P.machine.State} {n c} (path : Trace P.machine a b n c) (safe : Guard D (data a)) :
      Trace (machine P.machine 2) (state e a) (state e b) n c := by
    induction path with
    | refl a => exact (Trace.refl (state e a)).weaken le_rfl (by change (heap e a.heap).keys.card≤_;rw [keys])
    | @step a b u n c taken _ ih =>
      have gt : g < a.fresh := Finset.le_sup (f:=Nat.succ) (safe.live bound)
      have eq : stepExtra a e=e := by
        unfold stepExtra
        split <;> simp [cleared,←blank _ gt,Function.update_eq_self]
      have ev := RecordFields.step e taken
      rw [eq] at ev
      exact (Trace.step ev (ih (Protection.step safe taken).1)).weaken le_rfl
        (by change max (heap e a.heap).keys.card c≤_;rw [keys])
    | weaken _ ht hp ih => exact (ih safe).weaken ht hp
  obtain ⟨j,halt,path⟩ := run
  exact ⟨j,by simp [RecordFields.routine,halt,RecordFields.fields],lift path ok⟩

def clearList (d : ℕ) := (List.finRange (3+d)).filter (fun i => 3 ≤ i.val)

def widthCost (d : ℕ) := 2*(clearList d).length+5

def wide {d} (P : Routine (3+d) 4) : Routine (3+(d+4)) 6 :=
  let guardReg := Arena.head (3+d)
  let r := smallPort d 0
  let body := Routine.seq r ((ClearRegisters.code (clearList d)).code r) (routine P 2)
  .seq guardReg (Arena.blankPtr guardReg)
    (.seq guardReg (body.bank 4) (Arena.freePtr guardReg))

private theorem cleared_ports {d} (s : Store (3+d) 6) (i : Fin 3) :
    (ClearRegisters.clean s (clearList d)).reg (smallPort d i)=s.reg (smallPort d i) := by
  have bound : ¬3 ≤ i.val := by omega
  simp [ClearRegisters.clean,clearList,smallPort,bound]

private theorem guarded_ports {d} (s : Store (3+d) 6) (x y : ℝ)
    (left : s.reg (smallPort d 1)=.scalar x) (right : s.reg (smallPort d 2)=.scalar y)
    (j : Fin (3+d)) :
    let z := ClearRegisters.clean s (clearList d)
    z.reg j=s.reg (smallPort d 0) ∨ ∀ i,z.reg j≠.ptr i := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · dsimp only
    change (ClearRegisters.clean s (clearList d)).reg (smallPort d a)=_ ∨
      ∀ i,(ClearRegisters.clean s (clearList d)).reg (smallPort d a)≠.ptr i
    rw [cleared_ports]
    fin_cases a
    · exact .inl rfl
    · exact .inr fun _ h => Word.noConfusion (left.symm.trans h)
    · exact .inr fun _ h => Word.noConfusion (right.symm.trans h)
  · simp [ClearRegisters.clean,clearList]

private theorem undo (h : Rows 6) {g : ℕ} (absent : g∉h.keys) :
    (h.insert g (fun _ => .nil)).erase g=h := by
  apply Finmap.ext_lookup
  intro i
  by_cases eq : i=g
  · subst i
    simp [Finmap.lookup_eq_none.mpr (show g∉h from absent)]
  · simp [Finmap.lookup_erase_ne eq,Finmap.lookup_insert_of_ne _ eq]

/-- The adapter costs one temporary row and a constant number of
instructions depending only on the program's register count. -/
theorem wide_runs {d} (P : Routine (3+d) 4) (s : Store (3+(d+4)) 6)
    {h : Rows 4} (closed : Closed h (s.reg (smallPort (d+4) 0))) (kept : Kept h (Arena.project s.heap))
    (p : Point) (x : s.reg (smallPort (d+4) 1)=.scalar p.1)
    (y : s.reg (smallPort (d+4) 2)=.scalar p.2) (time space : ℕ) (answer : Option Point → Prop)
    (call : ∀ z : Store (3+d) 4, Kept h z.heap → z.reg (smallPort d 0)=s.reg (smallPort (d+4) 0) →
        z.reg (smallPort d 1)=.scalar p.1 → z.reg (smallPort d 2)=.scalar p.2 →
        ∃ t a, P.Runs z t time (z.size+space) ∧ t.heap=z.heap ∧ SmallReply t a ∧ answer a) :
    ∃ u a, (wide P).Runs s u (time+widthCost d) (s.size+(space+1)) ∧
      u.heap=s.heap ∧ SmallReply u a ∧ answer a := by
  let g := s.heap.keys.sup Nat.succ
  let reg := Arena.head (3+d)
  let m : Store (3+d+4) 6 := ⟨Function.update s.reg reg (.ptr g),s.heap.insert g (fun _ => .nil)⟩
  have ins : (Arena.blankPtr reg).Runs s m 1 (s.size+1) := Arena.blankPtr_runs s reg
  have fresh : g∉s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  have old (i) (hi : i∈h.keys) : i∈s.heap.keys := by
    obtain ⟨v,read⟩ := Finmap.mem_iff.mp hi
    simpa using (show i∈(Arena.project s.heap).keys from Finmap.mem_of_lookup_eq_some (kept _ _ read))
  have live : g∈m.heap := Finmap.mem_insert.mpr (.inl rfl)
  have keys : m.heap.keys=insert g s.heap.keys := by ext; simp [m,Finmap.mem_keys]
  have size : m.size=s.size+1 := by unfold Store.size;rw [keys,Finset.card_insert_of_notMem fresh]
  let b := m.base (K:=4)
  have entry (i : Fin 3) : b.reg (smallPort d i)=s.reg (smallPort (d+4) i) := by
    have ne : Fin.castAdd 4 (smallPort d i) ≠ reg := by
      intro eq;have := congrArg Fin.val eq;simp [reg,Arena.head,smallPort] at this;omega
    exact Function.update_of_ne ne ..
  let cleared := ClearRegisters.clean b (clearList d)
  let z := SecondaryEpoch.project cleared
  have addr : Kept h z.heap := by
    intro i row rd
    have ne : i≠g := fun eq => fresh (eq ▸ old i (Finmap.mem_of_lookup_eq_some rd))
    change (Arena.project m.heap).lookup i=_
    rw [Arena.project_lookup,show m.heap.lookup i=s.heap.lookup i from Finmap.lookup_insert_of_ne _ ne]
    rw [←Arena.project_lookup]
    exact kept _ _ rd
  have maxlive : g∈z.heap.keys := by
    change g∈(Arena.project m.heap).keys
    rw [Arena.project_keys];exact live
  obtain ⟨D,bound,safe⟩ := guarded closed z addr g (fun hi => fresh (old g hi)) maxlive (by
    intro i
    exact (guarded_ports b p.1 p.2 ((entry 1).trans x) ((entry 2).trans y) i).imp_left
      (fun eq => eq.trans (entry 0)))
  have blank (i) (hi : g < i) : Arena.metadata cleared.heap i = fun _ => .nil := by
    apply SecondaryEpoch.supported cleared
    change i∉(Arena.project m.heap).keys
    rw [Arena.project_keys,keys]
    intro here
    rcases Finset.mem_insert.mp here with rfl|mem
    · exact Nat.lt_irrefl _ hi
    · exact (not_le.mpr hi) (Nat.le_of_lt (Finset.le_sup (f:=Nat.succ) mem))
  obtain ⟨t,a,run,same,out,ans⟩ := call z addr ((cleared_ports b 0).trans (entry 0))
    ((cleared_ports b 1).trans ((entry 1).trans x)) ((cleared_ports b 2).trans ((entry 2).trans y))
  let w := store (Arena.metadata cleared.heap) t
  have go : (routine P 2).Runs cleared w time (z.size+space) := by
    have step := guarded_lift run _ blank bound safe
    rw [show store (Arena.metadata cleared.heap) z=cleared from SecondaryEpoch.restore _] at step
    exact step
  have wh : w.heap=m.heap := by
    change heap _ t.heap=_
    rw [same]
    exact Arena.heap_project m.heap
  let r := smallPort d 0
  have middle := Routine.seq_runs r (ClearRegisters.runs b (clearList d) r) go
  have lifted := Routine.bank_runs _ m.extra middle
  rw [show b.extend (m.extra (K:=4))=m from Store.extend_base m] at lifted
  let v := w.extend (m.extra (K:=4))
  have ptr : v.reg reg=.ptr g := by
    simp [v,Store.extend,reg,Arena.head,Store.extra,m]
  have vh : v.heap=m.heap := wh
  let u : Store (3+d+4) 6 := ⟨v.reg,v.heap.erase g⟩
  have free : (Arena.freePtr reg).Runs v u 1 v.size :=
    Arena.freePtr_runs v reg ptr (vh.symm ▸ live)
  have vs : v.size=m.size := congrArg (fun h : Rows 6 => h.keys.card) vh
  have zs : z.size=m.size := Arena.project_keys m.heap
    |> congrArg Finset.card
  have bs : b.size=m.size := rfl
  have whole := Routine.seq_runs reg ins (Routine.seq_runs reg lifted free)
  refine ⟨u,a,whole.mono ?_ ?_,?_,?_,ans⟩
  · unfold widthCost;omega
  · omega
  · change v.heap.erase g=s.heap
    rw [vh];exact undo _ fresh
  · have slot (i : Fin 3) : u.reg (smallPort (d+4) i)=t.reg (smallPort d i) :=
      congrArg (fun f : Store (3+d) 6 => f.reg (smallPort d i)) (Store.base_extend w (m.extra (K:=4)))
    cases a with
    | none => exact (slot 0).trans out
    | some _ => exact ⟨(slot 0).trans out.1,(slot 1).trans out.2.1,(slot 2).trans out.2.2⟩

end DCH.Primal.Physical.ChartIndex
