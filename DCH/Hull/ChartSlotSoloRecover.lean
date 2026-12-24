module

public import DCH.Hull.ChartSlotSoloCopyFrame
import Mathlib.Tactic

/-! Recover the actual sibling occurrence address stored by the lower walk, for both new and surviving lower shells. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {G M : Rows 9} {t u : Descent.Machine} {pre post xs : List Cell}
  {res : Replaced fork x p side outside J a G t}
open Merger.Physical.SharedHandle.Retained (read_live)
variable {b : Descent.Machine} {U V W : Rows 9} {P Q L R : List Cell}
  {z : Cell} {zs : List Upper.Promotion} {ok : Resident outside res pre post xs y u M}

def sibling (side : Bool) (l r : ℕ) := if side then l else r

theorem Replaced.edge (res : Replaced fork x p side outside J a G t)
    (src : Children H d S T l r A B) (hx : x∈fork.fork.upper) (pt : x.point=p) :
    Thread J (sibling side l r) (Wire.pair A B (!side)) ∧
    FingerTree.Code.read J child (otherField side)=some (.ptr (sibling side l r)) := by
  obtain ⟨_,hy,_,_,_⟩ := chosen res.issued hx pt
  obtain ⟨v,sent⟩ := res.issued.old
  obtain ⟨hull,thread⟩ := peer src side
  have up := Wire.ancestor fork.lowerLevel (fun z h => (fork.low z h).2) hy
  refine ⟨thread_after sent (thread.extend fork.extends_) (.inr (Wire.other_source hull outside)),?_⟩
  rw [sent.edge up (by cases side <;> decide)]
  cases side <;> exact Option.map_eq_some_iff.mpr ⟨_,fork.lowerLevel.data,rfl⟩

theorem Second.edge (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (pt : x.point=p) :
    FingerTree.Code.read W child (otherField side)=some (.ptr (sibling side l r)) := by
  have hx : x∈fork.fork.upper := by rw [snd.active];simp
  have rd := (res.edge outside src hx pt).2
  have hf : otherField side=3 ∨ otherField side=4 := by cases side <;> decide
  have fresh : child∉xs.map Cell.addr := by
    intro h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    exact ok.fresh v hv (eq.symm ▸ read_live rd)
  exact (snd.body.more (read_live ok.patch.count) _ (by omega)).trans
    ((ok.patch.same _ _ (by omega) (by omega) (by omega) (.inr (by omega)) (.inl fresh)).trans
      ((res.result.heap.same _ (read_live rd) _ (.inr (by omega)) (.inr (by omega))).trans rd))

theorem Second.recover (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (single : (if side then T else S)={p}) (pt : x.point=p)
    {v} (hv : v∈pre++xs++post) :
    ∃h∈Wire.pair A B (!side),h.point=v.point ∧ FingerTree.Code.read W v.addr 5=some (.ptr h.addr) := by
  have get (j) (rd : FingerTree.Code.read G v.addr 5=some (.ptr j)) :
      FingerTree.Code.read W v.addr 5=some (.ptr j) :=
    (snd.body.more (read_live ((ok.patch.same v.addr 5 (by decide) (by decide) (by decide)
      (.inr (by decide)) (.inr (by decide))).trans rd)) _ ⟨by decide,by decide,by decide,.inl (by decide)⟩).trans
      ((ok.patch.same _ _ (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans rd)
  by_cases inNew : v∈xs
  · obtain ⟨w,belong,point,lk⟩ := ok.attached _ inNew
    have hx : x∈fork.fork.upper := by rw [snd.active];simp
    obtain ⟨thread,ptr⟩ := res.edge outside src hx pt
    obtain ⟨h,hh,addr⟩ := List.mem_map.mp (belongs_addr belong ptr thread)
    obtain ⟨_,Y,_,th,mem⟩ := belong
    have eq : w.base=h.base := by
      have old := (Merger.Physical.SourceSplice.Chain.hasPayload th.cells mem).1
      have cur := (Merger.Physical.SourceSplice.Chain.hasPayload thread.cells hh).1
      rw [addr] at cur
      exact Word.ptr.inj (Option.some.inj (old.symm.trans cur))
    have same : w.point=h.point := by
      obtain ⟨r,rd,a,b⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload th.cells mem).2
      obtain ⟨s,lk,c,d⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload thread.cells hh).2
      rw [eq,lk] at rd
      cases rd
      exact Prod.ext (Word.scalar.inj (a.symm.trans c)) (Word.scalar.inj (b.symm.trans d))
    exact ⟨h,hh,same.symm.trans point,by rw [addr];exact get _ lk⟩
  have old : v∈pre++post := by simp only [List.mem_append] at hv ⊢;tauto
  have inLow : v∈fork.fork.lower := by
    rw [ok.split_];simp only [List.mem_append,List.mem_cons] at old ⊢;tauto
  obtain ⟨h,hh,same,link⟩ := facing src single inLow (point_neq ok.split_ ok.old v old)
  obtain ⟨_,sent⟩ := res.issued.old
  have mid := (sent.fixed (f:=5) (by decide)).trans link
  exact ⟨h,hh,same,get _ ((res.result.heap.same _ (read_live mid) _ (.inr (by decide))
    (.inr (by decide))).trans mid)⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
