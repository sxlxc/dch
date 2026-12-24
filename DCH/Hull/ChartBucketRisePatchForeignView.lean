module

public import DCH.Hull.ChartBucketRisePatchForeign
import Mathlib.Tactic

/-! Preserving the raw search tree and navigation rows while hiding a different page's terminal. -/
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

open QueryPageMachine (directory)

namespace Foreign
variable (off : Foreign h k p)
include off

theorem historical {w} (old : PageSeekMachine.Stored addr slot fb tag h l i d w)
    (ne : ∀e∈items_ l,addr e.data≠p) : PageSeekMachine.Stored addr slot fb tag k l i d w := by
  induction old with
  | tip rd valid good ref =>
    exact .tip (off _ _ rd (fun eq => by cases congrFun eq 1)) (off.cut valid) good (off.ref ref ne)
  | fork cut valid read ref _ _ il ir =>
    exact .fork (off.cut cut) valid (off.zero read (by intro bad;cases bad)) (off.ref ref ne)
      (il (fun _ he => ne _ (List.mem_append_left _ he)))
      (ir (fun _ he => ne _ (List.mem_append_right _ he)))

theorem cut_field {w c} {v : Fin 4}
    (old : Held h i v w) (cut : CutAt h fb i c) : Held k i v w := by
  obtain ⟨_,rd,ptr⟩ := old
  obtain ⟨_,_,_,hit,_⟩ := cut
  rw [Option.some.inj (rd.symm.trans hit)] at ptr
  exact ⟨_,off.zero hit (by intro bad;cases bad),ptr⟩

theorem nav {st}
    (valid : NavigationSidecar.At addr slot fb tag h st i j d)
    (ne : ∀e∈items_ st.dir,addr e.data≠p) :
    NavigationSidecar.At addr slot fb tag k st i j d := by
  obtain ⟨n,m,w,read,tree,lo,hi,aux,vl,vh⟩ := valid.get
  exact ⟨n,m,w,off.zero read (by intro bad;cases bad),off.historical tree ne,off.cut lo,off.cut hi,
    off.cut_field aux lo,vl,vh⟩

end Foreign
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
