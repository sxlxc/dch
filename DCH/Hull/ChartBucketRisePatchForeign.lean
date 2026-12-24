module

public import DCH.Hull.ChartBucketRisePatchTrioZones
import Mathlib.Tactic

/-! Foreign page markers are never used by page keys or by the directory leaves of a distinct child. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


open PageKeyMachine (PointAt)
open BTree.Addressed.DirectoryMachine (Stored)
open NavigationBuildMachine (Bounds)
open HierarchySeekMachine (Held)
variable {e : Item α} {p q reg : ℕ}
local notation "items_" => PageCollectMachine.items

def Foreign (h k : Rows 4) (p : ℕ) := ∀i row,h.lookup i=some row →
  row≠ρ .nil .nil (.ptr p) .nil → k.lookup i=some row

open QueryPageMachine (directory)
namespace Foreign
variable (off : Foreign h k p)
include off

theorem zero {r} (rd : h.lookup i=some r) (ne : r 0≠.nil) : k.lookup i=some r :=
  off _ _ rd (fun eq => ne (congrFun eq 0))

theorem point {x} (valid : PointAt h i x) : PointAt k i x := by
  obtain ⟨r,rd,a,b,c⟩ := valid
  exact ⟨r,off.zero rd (by rw [a];intro bad;cases bad),a,b,c⟩

theorem key {a} (valid : KeyAt h fb i a) : KeyAt k fb i a := by
  obtain ⟨_,_,rd,l,r⟩ := valid
  exact ⟨_,_,off.zero rd (by intro bad;cases bad),off.point l,off.point r⟩

theorem cut {a} (valid : CutAt h fb i a) : CutAt k fb i a := by
  obtain ⟨_,_,_,rd,l,r⟩ := valid
  exact ⟨_,_,_,off.zero rd (by intro bad;cases bad),off.key l,off.key r⟩

theorem directoryAt (valid : Stored (fun c => addr c.data) h (directory l) i)
    (ne : ∀e∈items_ l,addr e.data≠p) : Stored (fun c => addr c.data) k (directory l) i := by
  induction l generalizing i with
  | tip e =>
    cases valid with
    | tip cell =>
      exact .tip (off _ _ cell (fun eq => ne e List.mem_cons_self (Word.ptr.inj (congrFun eq 2))))
  | fork lo hi a b left right il ir =>
    cases valid with
    | fork cut value cell lhs rhs =>
      exact .fork cut value (off.zero cell (by intro bad;cases bad))
        (il lhs (fun _ he => ne _ (List.mem_append_left _ he)))
        (ir rhs (fun _ he => ne _ (List.mem_append_right _ he)))

theorem ref (valid : Ref addr h l i) (ne : ∀e∈items_ l,addr e.data≠p) :
    Ref addr k l i := by
  obtain ⟨_,_,_,desc,lower,upper,raw⟩ := valid.read
  exact ⟨_,_,_,off.zero desc (by intro bad;cases bad),off.zero lower (by intro bad;cases bad),
    off.zero upper (by intro bad;cases bad),off.directoryAt raw ne⟩

theorem link {u v : Fin 4} {w w' : Word} (valid : Held h i u w)
    (also : Held h i v w') (ne : w'≠ρ .nil .nil (.ptr p) .nil v) : Held k i u w := by
  obtain ⟨r,rd,at_⟩ := valid
  obtain ⟨_,hit,ptr⟩ := also
  obtain rfl := Option.some.inj (rd.symm.trans hit)
  exact ⟨_,off _ _ rd (fun eq => ne (ptr.symm.trans (congrFun eq v))),at_⟩

theorem edge {u : Fin 4} {w : Word} (valid : Held h i u w)
    (ne : w≠ρ .nil .nil (.ptr p) .nil u) : Held k i u w := off.link valid valid ne

theorem bounds (valid : Bounds addr slot fb tag h e)
    (ne : addr e.data≠p) : Bounds addr slot fb tag k e := by
  obtain ⟨base,side,hi,a,b,c,d,left_,right_,lo,up⟩ := valid.get
  refine ⟨?_,base,side,hi,off.edge a (by intro bad;cases bad),off.edge b (by intro bad;cases bad),
    off.link c d (by intro bad;cases bad),off.edge d (by intro bad;cases bad),off.cut left_,off.cut right_,lo,up⟩
  intro entry he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨v,i,rd,ptr,desc⟩ := valid.indexed _ List.mem_cons_self
  exact ⟨v,i,off _ _ rd (fun eq => by rw [eq] at ptr;cases ptr),ptr,
    off.ref desc (fun e he => (List.mem_singleton.mp he).symm ▸ ne)⟩

end Foreign
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
