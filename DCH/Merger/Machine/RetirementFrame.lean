module

public import DCH.Merger.Machine.RemovePrefix
import Mathlib.Tactic

/-! The old shell is always collected. The old base is collected unless
it still belongs to the opposite occurrence, and the stable public handle
is collected precisely when its coordinate vanishes from both sources. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retire
open PointerMachine FingerTree.Code SourceSplice Register
open scoped Classical

theorem read_kept (h : Storage) (d : Bool) (a : ℕ) (old : Cell) (other : Option Cell) (i : ℕ) (f : Fin 9)
    (shell : i≠old.addr) (base : i≠old.base ∨ other.map Cell.base=some old.base)
    (handle : i≠a ∨ (other.isSome ∧ f≠0 ∧ f≠side d)) :
    FingerTree.Code.read (kept h d a old other) i f=FingerTree.Code.read h i f := by
  cases other with
  | none =>
    have hbase := base.resolve_right (by simp)
    have haddr := handle.resolve_right (by simp)
    simpa [kept,clearSide,FingerTree.Code.read,Finmap.lookup_erase_ne haddr,Finmap.lookup_erase_ne hbase,Finmap.lookup_erase_ne shell] using
      read_set_other h a (side d) .nil i f (.inl haddr)
  | some y =>
    have write0 := read_set_other (clearSide h d a old) a 0 (.ptr y.base) i f (handle.imp_right (fun b => b.2.1))
    have writeSide := read_set_other h a (side d) .nil i f (handle.imp_right (fun b => b.2.2))
    have clr : FingerTree.Code.read (clearSide h d a old) i f=FingerTree.Code.read h i f := by
      simpa [clearSide,FingerTree.Code.read,Finmap.lookup_erase_ne shell] using writeSide
    by_cases eq : old.base=y.base
    · simpa [kept,eq] using write0.trans clr
    · have sep := base.resolve_right (by simpa using Ne.symm eq)
      simpa [kept,eq,FingerTree.Code.read,Finmap.lookup_erase_ne sep] using write0.trans clr

theorem kept_keys (h : Storage) (d : Bool) (a : ℕ) (old : Cell) (other : Option Cell) :
    (kept h d a old other).keys=
      let ks := h.keys.erase old.addr
      match other with
      | none => (ks.erase old.base).erase a
      | some y => if old.base=y.base then ks else ks.erase old.base := by
  cases other with
  | none => simp [kept,clearSide,Finmap.keys_erase,set_keys]
  | some y => by_cases eq : old.base=y.base <;> simp [kept,clearSide,Finmap.keys_erase,set_keys,eq]

theorem surviving {h : Storage} {d a base old y} (history : Fields h a base (owners d old (some y)))
    (point : y.point=old.point) (payload : HasPayload h y) (oldData : HasPayload h old)
    (sep : a≠old.addr) (opp : y.addr≠old.addr ∧ y.addr≠a) :
    Valid (kept h d a old (some y)) a old.point y.base (owners (!d) y none) := by
  let k := clearSide h d a old
  have oldBase := (base_away history oldData.2).symm
  have handleLive : a∈k.keys := by simp [k,clearSide,Finmap.keys_erase,set_keys,sep,Retained.read_live history.primary]
  have after (f : Fin 9) : FingerTree.Code.read (kept h d a old (some y)) a f=
      FingerTree.Code.read (setField k a 0 (.ptr y.base)) a f := by
    by_cases eq : old.base=y.base <;> simp [kept,k,eq,FingerTree.Code.read,Finmap.lookup_erase_ne oldBase]
  have first : FingerTree.Code.read (kept h d a old (some y)) a 0=some (.ptr y.base) := by rw [after];simp [set_read handleLive]
  have f (t : Bool) : FingerTree.Code.read (kept h d a old (some y)) a (side t)=some (ptr (((owners (!d) y none).atSide t).map Cell.addr)) := by
    rw [after,read_set_other _ _ _ _ _ _ (.inr (by cases t <;> decide))]
    change FingerTree.Code.read ((setField h a (side d) .nil).erase old.addr) a (side t)=_
    have own := history.shell t
    have orig := Retained.read_live history.primary
    by_cases sel : t=d
    · subst t
      have wrote : FingerTree.Code.read (setField h a (side d) .nil) a (side d)=some .nil := by simp [set_read orig]
      cases d <;> simpa [FingerTree.Code.read,Finmap.lookup_erase_ne sep,owners,Owners.atSide,ptr] using wrote
    · have dif : side t≠side d := by cases d <;> cases t <;> simp_all [side]
      have val := (read_set_other h a (side d) .nil a (side t) (.inr dif)).trans own
      cases d <;> cases t <;> first | exact False.elim (sel rfl) | simpa [FingerTree.Code.read,Finmap.lookup_erase_ne sep,owners,Owners.atSide] using val
  have goodBase (i : ℕ) (eq : i=y.base) : i≠old.base ∨ (some y : Option Cell).map Cell.base=some old.base := by
    by_cases e : y.base=old.base <;> simp_all
  have base_ := base_copy payload.2 (fun f _ => read_kept h d a old _ y.base f (base_not_shell payload.2 oldData)
    (goodBase _ rfl) (.inl (base_away history payload.2)))
  have shellR := (read_kept h d a old (some y) y.addr 0 opp.1 (.inl (base_not_shell oldData.2 payload).symm) (.inl opp.2)).trans payload.1
  refine ⟨⟨first,f⟩,⟨!d,y,by cases d <;> rfl,rfl⟩,?_⟩
  intro t z occ
  have eq : z=y := by cases t <;> cases d <;> simp_all [owners,Owners.atSide]
  subst z
  exact ⟨point,shellR,base_⟩

end DCH.Merger.Physical.SharedHandle.Retire
