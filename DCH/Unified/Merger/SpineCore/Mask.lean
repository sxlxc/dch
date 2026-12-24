module
public import DCH.Unified.Merger.DisjointCore.ReclaimLive
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open HeapFrame

/-- A cache has just one port, represented by a repeated index. -/
structure Patch where
  addr : ℕ
  a : Fin 10
  b : Fin 10

def Patch.reset (p : Patch) (row : Row) :=
  Function.update (Function.update row p.a Word.nil) p.b Word.nil

def Patch.Vacant (p : Patch) (g : Heap) :=
  ∃ row, g.lookup p.addr = some row ∧ row p.a = .nil ∧ row p.b = .nil

/-- An owner link may still name a retired cell between the splice and
the owner sweep. At publication, the geometric owner relation supplies the
new neighbors. -/
def OwnerPort (todo : List Patch) (i : ℕ) (j : Fin 10) :=
  ∃ p ∈ todo, p.a = 6 ∧ p.b = 7 ∧ p.addr = i ∧ (j = p.a ∨ j = p.b)

/-- The low six fields are read-only. Only pending owner links may
temporarily point outside the current domain. -/
structure Mask (g h : Heap) (todo : List Patch) : Prop where
  keys : h.keys = g.keys
  rows : ∀ i old, g.lookup i = some old → ∃ row, h.lookup i = some row ∧
    ∀ j, row j = old j ∨ 6 ≤ j.val ∧ old j = .nil ∧ (∃ a, (a ∈ g.keys ∨ OwnerPort todo i j) ∧ row j = .ptr a) ∧
      ∃ p ∈ todo, p.addr = i ∧ (j = p.a ∨ j = p.b)

namespace Mask
variable {g h : Heap} {todo : List Patch} {i : ℕ} {old : Row} {p : Patch}

theorem read (a : Mask g h todo) (lk : g.lookup i = some old) :
    ∃ row, h.lookup i = some row ∧ ∀ j : Fin 10, j.val < 6 → row j = old j := by
  obtain ⟨q,m,agree⟩ := a.rows _ _ lk
  exact ⟨_,m,fun j lt => (agree j).resolve_right fun e => lt.not_ge e.1⟩

theorem restore (a : Mask g h []) : h = g := by
  apply Finmap.ext_lookup
  intro i
  cases eq : g.lookup i with
  | none => exact Finmap.lookup_eq_none.mpr (by
      rw [← Finmap.mem_keys,a.keys,Finmap.mem_keys]
      exact Finmap.lookup_eq_none.mp eq)
  | some row =>
    obtain ⟨q,m,ok⟩ := a.rows _ _ eq
    rw [m]
    exact congrArg some (funext fun j => (ok j).resolve_right (by simp))

private theorem tail_target {j : Fin 10}
    (ptr : ∃ a, (a ∈ g.keys ∨ OwnerPort (p::todo) i j) ∧ old j = .ptr a)
    (off : p.addr ≠ i ∨ (j ≠ p.a ∧ j ≠ p.b)) :
    ∃ a, (a ∈ g.keys ∨ OwnerPort todo i j) ∧ old j = .ptr a := by
  obtain ⟨a,n,e⟩ := ptr
  refine ⟨a,n.imp_right ?_,e⟩
  rintro ⟨q,m,u,v,addr,f⟩
  refine ⟨q,(List.mem_cons.mp m).resolve_left ?_,u,v,addr,f⟩
  rintro rfl
  exact off.elim (fun n => n addr) (fun n => f.elim n.1 n.2)

theorem pop (a : Mask g h (p :: todo)) (vac : p.Vacant g) :
    ∃ row, h.lookup p.addr = some row ∧ Mask g (h.insert p.addr (p.reset row)) todo := by
  obtain ⟨base,lk,l,r⟩ := vac
  obtain ⟨row,m,ok⟩ := a.rows _ _ lk
  refine ⟨row,m,?_,?_⟩
  · rw [keys_insert_eq,Finset.insert_eq_of_mem
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some m)),a.keys]
  intro i old rd
  by_cases eq : i = p.addr
  · subst i
    obtain rfl := Option.some.inj (rd.symm.trans lk)
    refine ⟨_,Finmap.lookup_insert _,fun j => ?_⟩
    by_cases b : j = p.b
    · exact .inl (by rw [b,Patch.reset,Function.update_self,r])
    rw [Patch.reset,Function.update_of_ne b]
    by_cases c : j = p.a
    · exact .inl (by rw [c,Function.update_self,l])
    rw [Function.update_of_ne c]
    rcases ok j with e|⟨lo,nil,ptr,t,mem,addr,hits⟩
    · exact .inl e
    exact .inr ⟨lo,nil,tail_target ptr (.inr ⟨c,b⟩),t,(List.mem_cons.mp mem).resolve_left
      (by rintro rfl; exact hits.elim c b),addr,hits⟩
  obtain ⟨v,rd',valid⟩ := a.rows _ _ rd
  refine ⟨v,(Finmap.lookup_insert_of_ne _ eq).trans rd',fun j => ?_⟩
  rcases valid j with e|⟨lo,nil,ptr,t,mem,addr,hits⟩
  · exact .inl e
  exact .inr ⟨lo,nil,tail_target ptr (.inl (Ne.symm eq)),t,(List.mem_cons.mp mem).resolve_left
    (by rintro rfl;exact eq addr.symm),addr,hits⟩

end Mask

end DCH.Unified.Merger.SpineCore
