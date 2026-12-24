module

public import DCH.Hull.ChartSlotTable
public import DCH.Machine.ArenaFields
import Mathlib.Tactic

/-! Append the old stack of reusable routes to the batch removed by
the rank walk. Registers 0, 1, 2 hold stack, next serial and release
head. Registers 3, 4 hold the retired head and tail. Register 7 is
cleared for this test and the next one. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic.Tournament
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

abbrev Mem := Store 9 6
abbrev Text := Script 9 6
abbrev Code := Routine 9 6
variable {h : ℕ} {d : Table h} {xs ys : List (Route h)} {m k frame : Rows 6}

structure Patch (m k : Rows 6) (tail : Word) : Prop where
  keys : k.keys=m.keys
  outside : ∀i,tail≠.ptr i → k.lookup i=m.lookup i
  kept : ∀i row,m.lookup i=some row → ∃v,k.lookup i=some v ∧ ∀f : Fin 6,f≠0 → v f=row f

theorem Patch.refl (m : Rows 6) (tail : Word) : Patch m m tail :=
  ⟨rfl,fun _ _ => rfl,fun _ row rd => ⟨row,rd,fun _ _ => rfl⟩⟩

theorem patch_link {i : ℕ} {row : Row} (rd : m.lookup i=some row) (w : Word) :
    Patch m (link m i row w) (.ptr i) := by
  refine ⟨?_,fun j miss => Finmap.lookup_insert_of_ne _ (fun eq => miss (by rw [eq])),?_⟩
  · ext j
    simp only [link,Finmap.mem_keys,Finmap.mem_insert]
    exact ⟨fun p => p.elim (fun eq => eq.symm ▸ Finmap.mem_of_lookup_eq_some rd) id,Or.inr⟩
  · intro j r hit
    by_cases eq : j=i
    · subst j;cases Option.some.inj (rd.symm.trans hit)
      exact ⟨_,Finmap.lookup_insert _,fun _ ne => Function.update_of_ne ne ..⟩
    · exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).trans hit,fun _ _ => rfl⟩

theorem Patch.valid {w : Word} (change : Patch m k w) (old : d.Valid m) : d.Valid k := by
  refine ⟨old.bound,?_⟩
  intro r known
  obtain ⟨_,rd,code⟩ := old.read r known
  obtain ⟨v,hit,kept⟩ := change.kept _ _ rd
  exact ⟨v,hit,(kept _ (by decide)).trans code⟩

theorem Patch.disjoint {w : Word} (change : Patch m k w) (old : m.Disjoint frame) :
    k.Disjoint frame := by
  intro i hit
  have mem : i∈k.keys := hit
  rw [change.keys] at mem
  exact old _ mem

def splice : Text := .seq (assign (.clear 7)) (.branch (.equal 3 7) .skip
  (ops [.write 4 0 0,.assignment (.copy 3 0)]))

theorem splice_runs (s : Mem) (eq : s.heap=m ∪ frame)
    (retired : Chain d.addr m xs) (free : Chain d.addr m ys)
    (distinct : ((xs++ys).map d.addr).Nodup)
    (stack : s.reg 0=first d.addr ys) (head : s.reg 3=first d.addr xs)
    (tail : s.reg 4=last d.addr xs) :
    ∃t k,(splice.code 7).Runs s t 7 s.size ∧ t.heap=k ∪ frame ∧
      t.reg 0=first d.addr (xs++ys) ∧ t.reg 1=s.reg 1 ∧ t.reg 2=s.reg 2 ∧
      t.reg 7=.nil ∧ t.reg 3=s.reg 3 ∧ t.reg 4=s.reg 4 ∧ Patch m k (last d.addr xs) ∧ Chain d.addr k (xs++ys) := by
  cases xs with
  | nil =>
    have ev : splice.exec s=some (s.put 7 .nil) := by
      simp [splice,assign,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
        Store.put,head,first]
    exact ⟨_,m,(splice.sound 7 ev).1,eq,stack,rfl,rfl,rfl,rfl,rfl,.refl ..,free⟩
  | cons r xs =>
    obtain ⟨i,last_⟩ : ∃i,last d.addr (r::xs)=.ptr i := by
      unfold last
      cases hrev : (r::xs).reverse with
      | nil => simp at hrev
      | cons a _ => exact ⟨d.addr a,rfl⟩
    obtain ⟨row,rd⟩ := retired.lookup (last_mem last_)
    have ptr := tail.trans last_
    have read_ : s.heap.lookup i=some row := by
      rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
    let k := link m i row (first d.addr ys)
    let t : Mem := ⟨Function.update (Function.update s.reg 7 .nil) 0 (.ptr (d.addr r)),k ∪ frame⟩
    have ev : splice.exec s=some t := by
      simp [splice,assign,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
        Store.put,head,first,ptr,read_,stack,t,k,link,←Finmap.insert_union,←eq]
    refine ⟨t,k,(splice.sound 7 ev).1,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,
      retired.append free distinct last_ rd⟩
    rw [last_]
    exact patch_link rd _

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
