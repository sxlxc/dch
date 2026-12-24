module

public import DCH.FingerTree.Allocation
import Mathlib.Tactic

/-! Search-key maintenance on the same nine-field records used by the finger
search. A fresh parent's two extrema are read directly from its outer children. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code
open PointerMachine

def firstChild : Children ℕ → ℕ | .two a _ | .three a _ _ | .four a _ _ _ => a
def lastChild : Children ℕ → ℕ | .two _ b | .three _ _ b | .four _ _ _ b => b
def lastRegister : Children ℕ → Fin 10 | .two .. => 2 | .three .. => 3 | .four .. => 4

def keyCode (cs : Children ℕ) : List Op :=
  [.read 1 7 5,.read (lastRegister cs) 8 6,.put ⟨0,7,5⟩,.put ⟨0,8,6⟩]

theorem run_append (m : Memory) (a b : List Op) :
    runOps m (a++b) = (runOps m a).bind (runOps · b) := by
  induction a generalizing m with
  | nil => rfl
  | cons op ops ih =>
    cases h : op.apply m <;> simp [runOps,h,ih]

theorem fetch {m : Storage} {p : ℕ} {f : Fin 9} {w : Word} (h : read m p f = some w) :
    ∃ v, m.lookup p = some v ∧ v f = w := by
  cases hp : m.lookup p <;> simp [read,hp] at h
  exact ⟨_,rfl,h⟩

theorem setKeys (p : ℕ) (cs : Children ℕ) (m : Storage) (lo hi : Word)
    (parent : (m.lookup p).isSome) (inputL : read m (firstChild cs) 7 = some lo)
    (inputR : read m (lastChild cs) 8 = some hi) :
    ∃ fin, runOps ⟨familyRegs p cs,m⟩ (keyCode cs) = some fin ∧
      read fin.heap p 7 = some lo ∧ read fin.heap p 8 = some hi ∧
      (∀ u f, (u ≠ p ∨ (f ≠ 7 ∧ f ≠ 8)) → read fin.heap u f = read m u f) := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp parent
  obtain ⟨l,hl,low⟩ := fetch inputL
  obtain ⟨r,hr,high⟩ := fetch inputR
  let reg := Function.update (Function.update (familyRegs p cs) 5 lo) 6 hi
  let a := m.insert p (Function.update v 7 lo)
  let b := a.insert p (Function.update (Function.update v 7 lo) 8 hi)
  refine ⟨⟨reg,b⟩,?_,by simp [b,read],by simp [b,read],?_⟩
  · have first : familyRegs p cs 1 = .ptr (firstChild cs) := by cases cs <;> rfl
    have last : familyRegs p cs (lastRegister cs) = .ptr (lastChild cs) := by cases cs <;> rfl
    have safe : lastRegister cs ≠ 5 := by cases cs <;> simp [lastRegister]
    have root : familyRegs p cs 0 = .ptr p := rfl
    simp [keyCode,runOps,Op.apply,change,first,last,Function.update,safe,hl,hr,low,high,
      b,a,reg,root,hv]
  · intro u f h
    by_cases eq : u = p
    · subst u
      obtain ⟨f7,f8⟩ := h.resolve_left (not_not_intro rfl)
      simp [b,read,Function.update,hv,f7,f8]
    · simp [b,a,read,Finmap.lookup_insert_of_ne,eq]

def keyedFamily (cs : Children ℕ) : List Op :=
  (Op.allocate 0 :: (familyCode (familyArity cs)).map Op.put) ++ keyCode cs

theorem allocateKeyedFamily (cs : Children ℕ) (mem : Storage) (lo hi : ℝ)
    (live : ∀ x ∈ cs.list, (mem.lookup x).isSome)
    (inputL : read mem (firstChild cs) 7 = some (.scalar lo))
    (inputR : read mem (lastChild cs) 8 = some (.scalar hi)) :
    let m : Memory := ⟨childrenRegs cs,mem⟩
    let ops := keyedFamily cs
    ∃ fin : Memory, ∃ call : (program ops).Call (m.atPC ops 0) (fin.atPC ops ⟨ops.length,by omega⟩),
      call.time = cs.list.length+9 ∧ call.space ≤ mem.keys.card+1 ∧
      read fin.heap m.fresh 7 = some (.scalar lo) ∧ read fin.heap m.fresh 8 = some (.scalar hi) ∧
      (∀ x ∈ cs.list, read fin.heap x 2 = some (.ptr m.fresh)) ∧
      ∀ j : Fin 4, read fin.heap m.fresh ⟨3+j.val,by omega⟩ =
        some (((cs.list[j.val]?).map Word.ptr).getD .nil) := by
  let m : Memory := ⟨childrenRegs cs,mem⟩
  let init := mem.insert m.fresh (fun _ => .nil)
  let put := familyCode (familyArity cs)
  obtain ⟨a,ra,ha⟩ := buildFamily cs mem live
  have fam := family_readback m.fresh cs init a ha
  have preserve (u : ℕ) (hu : u ∈ cs.list) (f : Fin 9) (hf : 7 ≤ f.val) : read a u f = read mem u f := by
    have hn : u ≠ m.fresh := by
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (live u hu)
      exact fun h => m.fresh_absent (h ▸ Finmap.mem_of_lookup_eq_some hv)
    rw [ha]
    have f2 : (2 : Fin 9) ≠ f := by omega
    have f3 : (3 : Fin 9) ≠ f := by omega
    have f4 : (4 : Fin 9) ≠ f := by omega
    have f5 : (5 : Fin 9) ≠ f := by omega
    have f6 : (6 : Fin 9) ≠ f := by omega
    cases cs <;> simp [familyCode,familyArity,observed,f2,f3,f4,f5,f6,read,hn,Finmap.lookup_insert_of_ne,m]
  have parent : (a.lookup m.fresh).isSome := by
    obtain ⟨v,hv,_⟩ := fetch (fam.2 0)
    simp [hv]
  have cl : firstChild cs ∈ cs.list := by cases cs <;> simp [Children.list,firstChild]
  have cr : lastChild cs ∈ cs.list := by cases cs <;> simp [Children.list,lastChild]
  obtain ⟨fin,rk,hl,hr,hother⟩ := setKeys m.fresh cs a _ _ parent
    ((preserve _ cl 7 (by decide)).trans inputL) ((preserve _ cr 8 (by decide)).trans inputR)
  have complete : runOps m (keyedFamily cs) = some fin := by
    rw [keyedFamily,run_append,ra]; exact rk
  obtain ⟨call,ht,hs⟩ := run_program _ m fin complete
  refine ⟨fin,call,ht.trans ?_,hs.trans ?_,hl,hr,?_,?_⟩
  · cases cs <;> rfl
  · cases cs <;> simp [keyedFamily,m,familyArity,familyCode,keyCode,Op.allocations]
  · intro x hx
    exact (hother x 2 (.inr (by decide))).trans (fam.1 x hx)
  · intro j
    exact (hother _ _ (.inr (by constructor <;> apply Fin.ne_of_val_ne <;> simp <;> omega))).trans (fam.2 j)

end DCH.FingerTree.Code
