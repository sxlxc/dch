module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginPurge
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitCoverage
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexMargin
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Indexing
open DisjointCoreCreate InitLane
open DisjointCoreBack (Segment)
variable {M : Layout} {h g : Heap} {x : Data} {d : Bool} {l t : Segment} {P : ℕ → Prop}

open Old (Journal entry Coverage marks)
variable {src stock : Bool → List SiteData} {book : Journal}
namespace Old.Coverage

variable (ok : Coverage book M x src stock)
include ok

theorem ready (pins : PinsAt M x h) : ∀ o a, Finish.Margin.valid o book h a := by
  rintro (_|_) a
  case true =>
    rcases ok.origin a with no|⟨v,m,eq⟩
    · exact .inl no
    exact .inr ⟨_,(pins.origin _ m).live,eq⟩
  change (entry book a).2.1 = .nil ∨ ∃ i ∈ h, (entry book a).2.1 = .ptr i
  rcases ok.route a with no|⟨d,v,m,hit,_⟩
  · exact .inl (by rw [no];rfl)
  refine .inr ⟨_,?_,hit⟩
  rcases v with v|c
  · have mem : v ∈ x.lane d := by simpa [HitBalance.slots] using m
    exact (pins.origin v (by cases d <;> simp [Data.all,mem])).live
  have mem : c ∈ x.cuts d := by simpa [HitBalance.slots] using m
  exact (pins.cut c (Cut.both mem)).1

theorem steady (pins : PinsAt M x h)
    (ch : CutUndo.Edits h g (Finish.Margin.touched book)) : Steady M h g := by
  refine ⟨ch.keys,?_⟩
  intro i n
  apply ch.away
  rintro j w (⟨a,hit,_⟩|⟨a,hit,_⟩)
  case inr =>
    change (Old.entryOrigin book a).2.1 = .ptr i at hit
    rcases ok.origin a with no|⟨v,m,eq⟩
    · rw [no] at hit;contradiction
    obtain rfl := Word.ptr.inj (eq.symm.trans hit)
    exact n (pins.origin v m).active
  change (entry book a).2.1 = .ptr i at hit
  rcases ok.route a with no|⟨d,v,m,eq,_⟩
  · rw [no] at hit; contradiction
  obtain rfl := Word.ptr.inj (eq.symm.trans hit)
  apply n
  rcases v with v|c
  · have mem : v ∈ x.lane d := by simpa [HitBalance.slots] using m
    exact (pins.origin v (by cases d <;> simp [Data.all,mem])).active
  have mem : c ∈ x.cuts d := by simpa [HitBalance.slots] using m
  exact (pins.cut c (Cut.both mem)).2.1

theorem changed (pins : PinsAt M x h) (i : ℕ) (j : Fin 4) (w : Word) :
    Finish.Margin.touched book i (fields M i j) w ↔ marks book i w := by
  constructor
  · rintro (⟨a,eq,_,hit⟩|⟨a,eq,field,_⟩)
    · exact ⟨a,eq,hit.symm⟩
    change (Old.entryOrigin book a).2.1 = .ptr i at eq
    change fields M i j ∈ ([4,5] : List (Fin 10)) at field
    rcases ok.origin a with no|⟨v,m,e⟩
    · rw [no] at eq;contradiction
    rw [Word.ptr.inj (eq.symm.trans e),fields,(pins.origin _ m).edge] at field
    fin_cases j <;> exact absurd field (by decide)
  rintro ⟨a,eq,hit⟩
  refine .inl ⟨a,eq,?_,hit.symm⟩
  change fields M i j ∈ Finish.Margin.fields (entry book a).2.2
  rcases ok.route a with no|⟨d,v,m,target,tag⟩
  · rw [no] at eq; contradiction
  rw [tag,Word.ptr.inj (target.symm.trans eq)]
  unfold fields
  cases M.cut i <;> simp [Finish.Margin.fields,TieBookWrapper.bit] <;> fin_cases j <;> decide

omit ok in
theorem clean_cell (w : Word) (i : ℕ) :
    cell (if marks book i w then .nil else w) =
      (cell w).filter (fun v => decide (¬marks book i v)) := by
  by_cases m : marks book i w <;> by_cases n : w = .nil <;> simp [cell,m,n]

theorem busy_eq (pins : PinsAt M x h) (ch : CutUndo.Edits h g (Finish.Margin.touched book)) (i : ℕ) :
    busy M g i = (busy M h i).filter (fun v => decide (¬marks book i v)) := by
  by_cases m : i ∈ h
  · obtain ⟨r,lk⟩ := Finmap.mem_iff.mp m
    obtain ⟨t,rd,out⟩ := ch.read _ _ lk
    simp only [busy,lk,rd,Option.map_some,Option.getD_some,four,out,ok.changed pins,
      List.filter_append,clean_cell]
  have off : i ∉ g := by rwa [←Finmap.mem_keys,ch.keys,Finmap.mem_keys]
  simp [busy,Finmap.lookup_eq_none.mpr m,Finmap.lookup_eq_none.mpr off]

theorem remainder (pins : PinsAt M x h) (ch : CutUndo.Edits h g (Finish.Margin.touched book))
    {s : HitBalance.Slot} (mem : s ∈ HitBalance.slots x d)
    (old : (busy M h (address M s)).Perm (requests names (src (!d)) (address names s))) :
    (busy M g (address M s)).Perm (requests names (stock (!d)) (address names s)) := by
  rw [ok.busy_eq pins ch]
  exact (old.filter _).trans (ok.filter d s mem)

end Old.Coverage
end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
