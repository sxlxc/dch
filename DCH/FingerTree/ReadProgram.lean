module

public import DCH.Machine
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! Compile finite read-and-compare control blocks to a single bounded-record
pointer machine. Jumps transfer control between named blocks, including loop
backedges. The simulation records every primitive instruction. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.ReadCode
open PointerMachine

inductive Block (r f : ℕ) (B : Type) where
  | halt
  | jump (dst : B)
  | read (ptr : Fin r) (field : Fin f) (dst : Fin r) (tail : Block r f B)
  | copy (src dst : Fin r) (tail : Block r f B)
  | less (a b : Fin r) (yes no : Block r f B)
  | equal (a b : Fin r) (yes no : Block r f B)

variable {r f : ℕ} {B : Type}
namespace Block

def Pos : Block r f B → Type
  | .halt | .jump _ => Unit
  | .read _ _ _ a | .copy _ _ a => Option (Pos a)
  | .less _ _ a b | .equal _ _ a b => Option (Pos a ⊕ Pos b)

instance posFin (t : Block r f B) : Fintype t.Pos :=
  match t with
  | .halt | .jump _ => inferInstanceAs (Fintype Unit)
  | .read _ _ _ a | .copy _ _ a =>
    letI := posFin a
    inferInstanceAs (Fintype (Option a.Pos))
  | .less _ _ a b | .equal _ _ a b =>
    letI := posFin a
    letI := posFin b
    inferInstanceAs (Fintype (Option (a.Pos ⊕ b.Pos)))

def start : (t : Block r f B) → t.Pos
  | .halt | .jump _ => ()
  | .read .. | .copy .. | .less .. | .equal .. => none

abbrev Registers (r : ℕ) := Fin r → Word
abbrev Heap (f : ℕ) := Finmap (fun _ : ℕ => Fin f → Word)

def emit {L : Type} (link : Fin r) (entry : B → L) (t : Block r f B) :
    (t.Pos → L) → t.Pos → Instruction (Fin r) (Fin f) L :=
  match t with
  | .halt => fun _ _ => .halt
  | .jump b => fun _ _ => .equal link link (entry b) (entry b)
  | .read a f d tail => fun label p => match p with
    | none => .read a f d (label (some tail.start))
    | some j => emit link entry tail (fun i => label (some i)) j
  | .copy a d tail => fun label p => match p with
    | none => .copy a d (label (some tail.start))
    | some j => emit link entry tail (fun i => label (some i)) j
  | .less a b yes no => fun label p => match p with
    | none => .less a b (label (some (.inl yes.start))) (label (some (.inr no.start)))
    | some (.inl j) => emit link entry yes (fun i => label (some (.inl i))) j
    | some (.inr j) => emit link entry no (fun i => label (some (.inr i))) j
  | .equal a b yes no => fun label p => match p with
    | none => .equal a b (label (some (.inl yes.start))) (label (some (.inr no.start)))
    | some (.inl j) => emit link entry yes (fun i => label (some (.inl i))) j
    | some (.inr j) => emit link entry no (fun i => label (some (.inr i))) j

def eval (mem : Heap f) (t : Block r f B) (reg : Registers r) : Option (B × Registers r) :=
  match t with
  | .halt => none
  | .jump b => some (b,reg)
  | .read a j d tail => do
    let .ptr addr := reg a | none
    let v ← mem.lookup addr
    eval mem tail (Function.update reg d (v j))
  | .copy a d tail => eval mem tail (Function.update reg d (reg a))
  | .less a b yes no => do
    let .scalar x := reg a | none
    let .scalar y := reg b | none
    if x < y then eval mem yes reg else eval mem no reg
  | .equal a b yes no => if reg a = reg b then eval mem yes reg else eval mem no reg

def budget : Block r f B → ℕ
  | .halt => 0
  | .jump _ => 1
  | .read _ _ _ t | .copy _ _ t => t.budget+1
  | .less _ _ a b | .equal _ _ a b => max a.budget b.budget+1

end Block
open Block

/-- A read-only execution segment with a bound on primitive instructions. -/
inductive Walk (M : PointerMachine) : M.State → M.State → ℕ → Prop
  | refl (s : M.State) : Walk M s s 0
  | next {s t u k} (step : M.step s = some t) (heap : t.heap = s.heap) (rest : Walk M t u k) :
    Walk M s u (k+1)
  | weaken {s t k n} (seg : Walk M s t k) (bound : k ≤ n) : Walk M s t n

theorem Walk.prepend {M : PointerMachine} {s t u : M.State} {k : ℕ} (w : Walk M t u k)
    (h : M.step s = some t) (heap : t.heap = s.heap) : Walk M s u (k+1) := .next h heap w

theorem Walk.then_ {M : PointerMachine} {s t u : M.State} {k n : ℕ} (a : Walk M s t k)
    (b : Walk M t u n) : Walk M s u (k+n) := by
  induction a with
  | refl => simpa using b
  | next st heap _ ih => simpa only [Nat.succ_add] using Walk.next st heap (ih b)
  | weaken _ le ih => exact (ih b).weaken (Nat.add_le_add_right le _)

theorem Walk.call {M : PointerMachine} {s t : M.State} {k : ℕ} (w : Walk M s t k)
    (halt : M.code t.pc = .halt) : ∃ c : M.Call s t, c.time ≤ k ∧ ∀ u ∈ c.states, u.heap = s.heap := by
  induction w with
  | refl s => exact ⟨⟨[],[s],.refl s,halt⟩,le_rfl,by simp⟩
  | @next s t u k step heap _ ih =>
    obtain ⟨c,ht,hmem⟩ := ih halt
    refine ⟨⟨s.pc::c.instructions,s::c.states,.stepL ⟨rfl,step⟩ c.exec,c.halted⟩,Nat.succ_le_succ ht,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · rfl
    · exact (hmem v hv).trans heap
  | weaken _ le ih =>
    obtain ⟨c,hc,hm⟩ := ih halt
    exact ⟨c,hc.trans le,hm⟩

variable [Fintype B] (stream : B → Block r f B) (link : Fin r)

abbrev Positions := (b : B) × (stream b).Pos

def entry (b : B) : Fin (Fintype.card (Positions stream)) :=
  Fintype.equivFin (Positions stream) ⟨b,(stream b).start⟩

abbrev machine : PointerMachine where
  registers := r
  fields := f
  labels := Fintype.card (Positions stream)
  code := fun i =>
    let p := (Fintype.equivFin (Positions stream)).symm i
    (stream p.1).emit link (entry stream) (fun q => Fintype.equivFin (Positions stream) ⟨p.1,q⟩) p.2

def atLabel (pc : Fin (Fintype.card (Positions stream))) (reg : Registers r) (mem : Heap f) :
    (machine stream link).State := ⟨pc,reg,mem⟩

theorem atLabel_pc (pc : Fin (Fintype.card (Positions stream))) (reg : Registers r) (mem : Heap f) :
    (atLabel stream link pc reg mem).pc = pc := rfl

theorem compileBlock (t : Block r f B) (label : t.Pos → Fin (Fintype.card (Positions stream)))
    (embedded : ∀ i, (machine stream link).code (label i) = t.emit link (entry stream) label i)
    (mem : Heap f) (reg fin : Registers r) (dst : B) (he : t.eval mem reg = some (dst,fin)) :
    Walk (machine stream link) (atLabel stream link (label t.start) reg mem)
      (atLabel stream link (entry stream dst) fin mem) t.budget := by
  induction t generalizing reg with
  | halt => contradiction
  | jump b =>
    have hp : (b,reg) = (dst,fin) := Option.some.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact (Walk.refl (atLabel stream link (entry stream b) reg mem)).prepend (by
      rw [step,atLabel_pc,embedded _]
      simp [atLabel,emit,start]) rfl
  | read a j d tail ih =>
    cases ha : reg a with
    | nil => simp [eval,ha] at he
    | scalar x => simp [eval,ha] at he
    | ptr addr =>
      cases hc : mem.lookup addr with
      | none => simp [eval,ha,hc] at he
      | some v =>
        let next := Function.update reg d (v j)
        have h := ih (fun i => label (some i)) (fun i => embedded (some i)) next (by simpa [eval,ha,hc,next] using he)
        exact h.prepend (s := atLabel stream link (label none) reg mem) (by rw [step,atLabel_pc,embedded none]; simp [atLabel,emit,start,next,ha,hc]) rfl
  | copy a d tail ih =>
    have h := ih (fun i => label (some i)) (fun i => embedded (some i)) _ he
    exact h.prepend (s := atLabel stream link (label none) reg mem) (by rw [step,atLabel_pc,embedded none]; rfl) rfl
  | less a b yes no iy ino =>
    cases ha : reg a with
    | nil => simp [eval,ha] at he
    | ptr v => simp [eval,ha] at he
    | scalar x =>
      cases hb : reg b with
      | nil => simp [eval,ha,hb] at he
      | ptr v => simp [eval,ha,hb] at he
      | scalar y =>
        by_cases cmp : x < y
        · have h := iy (fun i => label (some (.inl i))) (fun i => embedded (some (.inl i))) reg
              (by simpa [eval,ha,hb,cmp] using he)
          exact (h.prepend (s := atLabel stream link (label none) reg mem) (by rw [step,atLabel_pc,embedded none]; simp [atLabel,emit,start,ha,hb,cmp]) rfl).weaken
            (Nat.succ_le_succ (le_max_left ..))
        · have h := ino (fun i => label (some (.inr i))) (fun i => embedded (some (.inr i))) reg
              (by simpa [eval,ha,hb,cmp] using he)
          exact (h.prepend (s := atLabel stream link (label none) reg mem) (by rw [step,atLabel_pc,embedded none]; simp [atLabel,emit,start,ha,hb,cmp]) rfl).weaken
            (Nat.succ_le_succ (le_max_right ..))
  | equal a b yes no iy ino =>
    by_cases cmp : reg a = reg b
    · have h := iy (fun i => label (some (.inl i))) (fun i => embedded (some (.inl i))) reg
          (by simpa [eval,cmp] using he)
      exact (h.prepend (s := atLabel stream link (label none) reg mem) (by rw [step,atLabel_pc,embedded none]; simp [atLabel,emit,start,cmp]) rfl).weaken
        (Nat.succ_le_succ (le_max_left ..))
    · have h := ino (fun i => label (some (.inr i))) (fun i => embedded (some (.inr i))) reg
          (by simpa [eval,cmp] using he)
      exact (h.prepend (s := atLabel stream link (label none) reg mem) (by rw [step,atLabel_pc,embedded none]; simp [atLabel,emit,start,cmp]) rfl).weaken
        (Nat.succ_le_succ (le_max_right ..))

theorem compileEntry (b dst : B) (mem : Heap f) (reg fin : Registers r)
    (he : (stream b).eval mem reg = some (dst,fin)) :
    Walk (machine stream link) (atLabel stream link (entry stream b) reg mem)
      (atLabel stream link (entry stream dst) fin mem) (stream b).budget := by
  apply compileBlock stream link (stream b) (fun i => Fintype.equivFin (Positions stream) ⟨b,i⟩) _ mem reg fin dst he
  intro i
  change (fun p : Positions stream => (stream p.1).emit link (entry stream)
    (fun q => Fintype.equivFin (Positions stream) ⟨p.1,q⟩) p.2)
    ((Fintype.equivFin (Positions stream)).symm ((Fintype.equivFin (Positions stream)) ⟨b,i⟩)) = _
  rw [Equiv.symm_apply_apply]

theorem haltEntry (b : B) (h : stream b = .halt) :
    (machine stream link).code (entry stream b) = .halt := by
  let inspect (p : Positions stream) := (stream p.1).emit link (entry stream)
    (fun q => Fintype.equivFin (Positions stream) ⟨p.1,q⟩) p.2
  change inspect ((Fintype.equivFin (Positions stream)).symm ((Fintype.equivFin (Positions stream)) _)) = _
  rw [Equiv.symm_apply_apply]
  have halt (t : Block r f B) (label : t.Pos → Fin (Fintype.card (Positions stream))) (eq : t = .halt) :
      t.emit link (entry stream) label t.start = .halt := by subst t; rfl
  exact halt _ _ h

end DCH.FingerTree.ReadCode
