module

public import DCH.Unified.Merger.MergerBands.Renew
public import DCH.Unified.Merger.MergerBands.Banks
public import DCH.Unified.Merger.MergerBands.Bands
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

theorem Blocks.congr {a b : Row} {ls : List Slot} {g : Rows 10}
    (h : Blocks a ls g) (eq : ∀ z ∈ ls, a z.1 = b z.1) : Blocks b ls g := by
  induction h with
  | nil => exact .nil
  | @cons i f rest _ _ _ sep k n path _ ih =>
    exact .cons sep k n (by rw [← show a i = b i from eq (i,f) List.mem_cons_self];exact path)
      (ih fun z m => eq z (.tail _ m))

namespace Renew
open SymbolicCreate

structure Prepared (s : Mem) (regs : Fin CreateRegs → Word) (w : Window) (base : Rows 10) : Prop where
  scratch : ∃ a, s.heap = a ∪ base ∧ a.Disjoint base ∧
    a.keys.card = w.guards.length + w.markers.length + w.vertices.length ∧
    Blocks (fun i => regs (cReg i)) [(0,3),(1,2),(2,2)] a
  guards : ∃ as_, regs cInGuards = Arena.front as_ .nil ∧ GuardCells base s.heap w.guards as_
  markers : ∃ as_, regs cInMarkers = Arena.front as_ .nil ∧ PtCells base s.heap w.markers as_
  vertices : ∃ as_, regs cInVertices = Arena.front as_ .nil ∧ PtCells base s.heap w.vertices as_
  bands : Gaps.Bands base (s.reg 0) w.gaps

def fromBands := Banks.feed Gaps.routine routine 1 cInGaps

def rate := clock + 38

theorem fromBands_runs {s : Mem} {regs : Fin CreateRegs → Word}
    {w : Window} {base : Rows 10} (a : Prepared s regs w base) :
    ∃ (u : Mem) (t : Machine) (l r : Rows 10),
      fromBands.Runs (Banks.store s.reg regs s.heap) (Banks.store u.reg t.reg t.heap)
        ((w.size+1)*rate) (s.size+3*w.size) ∧ Installed t w base l r := by
  obtain ⟨⟨h,heap,sep,len,blocks⟩,⟨ga,gg,gc⟩,⟨ma,mm,mc⟩,⟨va,vv,vc⟩,bands⟩ := a
  have inc : Seed.Contains base s.heap := by rw [heap];exact fun _ _ => under sep
  obtain ⟨u,g,ads,run,hu,dis,k,n,num,path,cells,front,_⟩ := Gaps.routine_runs inc bands
  let v := Store.put (⟨regs,u.heap⟩ : Machine) cInGaps (u.reg 1)
  have save (i : Fin 10) (ne : i ≠ 3) : v.reg (cReg i) = regs (cReg i) :=
    Function.update_of_ne (cReg_ne ne) _ _
  have sub : HeapSub s.heap v.heap := by
    change HeapSub s.heap u.heap; rw [hu]; exact heapSub_union_right dis
  have d := dis
  rw [heap,rows_disjoint_union_right] at d
  have ready : Ready v w base := by
    refine ⟨⟨g ∪ h,hu.trans (by rw [heap,rows_union_assoc]),rows_disjoint_union_left.mpr ⟨d.2,sep⟩,
      ?_,.cons d.1 k n ?_ (blocks.congr ?_)⟩,
      ⟨ga,(save 0 (by decide)).trans gg,gc.mono (HeapSub.refl base) sub⟩,
      ⟨ma,(save 1 (by decide)).trans mm,mc.mono (HeapSub.refl base) sub⟩,
      ⟨va,(save 2 (by decide)).trans vv,vc.mono (HeapSub.refl base) sub⟩,
      ⟨ads,?_,cells.mono (HeapSub.refl base) ?_⟩⟩
    · rw [rows_union_card d.1,k,List.toFinset_card_of_nodup n,num,len,Window.size];omega
    · change Spine 2 g (v.reg cInGaps) ads
      simpa [v,Store.put] using path
    · intro z m
      exact (save z.1 (by simp at m;rcases m with rfl|rfl|rfl <;> decide)).symm
    · simpa [v,Store.put] using front
    change HeapSub g u.heap;rw [hu];exact heapSub_union_left _ _
  obtain ⟨t,l,r,go,out⟩ := routine_runs ready
  have full := Banks.feed_runs (b:=regs) 1 cInGaps run go
  have us := run.output_size
  have sz : v.size = u.size := rfl
  have le : w.gaps.length ≤ w.size := Nat.le_add_left ..
  refine ⟨u,t,l,r,full.mono ?_ (by omega),out⟩
  rw [rate,Nat.mul_add]
  omega

end Renew
end DCH.Unified.Merger.MergerBands
