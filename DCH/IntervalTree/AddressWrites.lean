module

public import DCH.IntervalTree.AddressLayout
import Mathlib.Tactic

/-! The component holding a line may be read directly by its address.
Endpoint insertion writes the cached lower and upper extremes of the
one or two records produced at each visited level. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Cslib.Algorithms.Lean Set

def writeRoots (h : ℕ) (v : Growth (Tree h)) (rest : List Site) : List Site :=
  match v with
  | .one t => self h t::rest
  | .two t r => self h t::self h r::rest

theorem mem_writeRoots {h v rest} (a : Site) :
    a ∈ writeRoots h v rest ↔ (∃ t ∈ v.elems, self h t=a) ∨ a ∈ rest := by
  cases v <;> simp [writeRoots,Growth.elems,eq_comm,or_assoc]

@[simp] theorem writeRoots_size (h : ℕ) (v : Growth (Tree h)) (rest : List Site) :
    (writeRoots h v rest).length ≤ rest.length+2 := by cases v <;> simp [writeRoots]

def growWrites (g : ℕ) (x : ℝ) (parent fresh : ℕ) : (h : ℕ) → Tree h → TimeM ℕ (Batch h × List Site)
  | 0,t =>
    let z := grow g x parent fresh 0 t
    ⟨(z.ret,writeRoots 0 z.ret.result []),z.time+5⟩
  | h+1,t =>
    let site := Directory.seek x t.2.dir []
    let child := growWrites g x t.1 fresh h site.ret.entry.data
    let up := t.2.repair g site.ret (child.ret.1.result.map (entry h))
    let next := attach t.1 parent child.ret.1 up.ret
    ⟨(next,writeRoots (h+1) next.result child.ret.2),site.time+child.time+up.time+21⟩

theorem growWrites_sim (g : ℕ) (x : ℝ) (p f h : ℕ) (t : Tree h) :
    let out := growWrites g x p f h t
    out.ret.1=(grow g x p f h t).ret ∧ out.ret.2.length≤2*(h+1) ∧ out.time=(grow g x p f h t).time+5*(h+1) := by
  induction h generalizing p f with
  | zero => exact ⟨rfl,writeRoots_size ..,rfl⟩
  | succ h ih =>
    obtain ⟨sim,len,clock⟩ := ih t.1 f (Directory.seek x t.2.dir []).ret.entry.data
    simp only [growWrites,grow,sim,clock]
    exact ⟨trivial,(writeRoots_size ..).trans (by omega),by omega⟩

private theorem forest_form {h} (p old : ℕ) (b : Batch h) (ps : Growth (Store (Tree h))) (z : Site) :
    z ∈ allSites (h+1) (attach old p b ps).result ↔
    (∃ q ∈ (attach old p b ps).result.elems, self (h+1) q=z) ∨
      ∃ c ∈ ps.elems.flatMap Store.entries, z ∈ sites h c.data := by
  cases ps <;> simp [allSites,attach,Growth.elems,sites,subSites,List.mem_flatMap,or_assoc,eq_comm]
  aesop

theorem growWrites_sites {g n h} (hg : 2≤g) (t : Tree h) (v : Valid g n h t) (p f : ℕ) (x : ℝ) :
    let out := (growWrites g x p f h t).ret
    ∀ z, (z ∈ out.2 → z ∈ allSites h out.1.result) ∧
      (z ∈ allSites h out.1.result → z ∈ out.2 ∨ z ∈ sites h t) := by
  dsimp only
  induction h generalizing n p f with
  | zero =>
    intro z; cases step : (grow g x p f 0 t).ret.result <;> simp [growWrites,step,writeRoots,allSites,Growth.elems,sites] <;> tauto
  | succ h ih =>
    let site := (Directory.seek x t.2.dir []).ret
    let child := (growWrites g x t.1 f h site.entry.data).ret
    let ps := (t.2.repair g site (child.1.result.map (entry h))).ret
    let next := attach t.1 p child.1 ps
    have old := t.2.dir.page.position_eq x
    let pos := t.2.dir.page.position x
    change pos.left++pos.val::pos.right=t.2.entries at old
    have fromOld (c : Child (Tree h)) (m : c ∈ pos.left ∨ c ∈ pos.right) : c ∈ t.2.entries := by
      rw [←old]; exact m.elim (List.mem_append_left _) (fun hit => List.mem_append_right _ (List.mem_cons_of_mem _ hit))
    have seq := Store.repair_entries hg t.2 (count_fields t v) x (child.1.result.map (entry h))
    change ps.elems.flatMap Store.entries = pos.left++(child.1.result.map (entry h)).elems++pos.right at seq
    have middle (z : Site) (mem : z ∈ allSites h child.1.result) :
        ∃ c ∈ ps.elems.flatMap Store.entries, z ∈ sites h c.data := by
      obtain ⟨q,mq,seen⟩ := List.mem_flatMap.mp mem
      refine ⟨entry h q,?_,by rw [entry_data]; exact seen⟩
      rw [seq,Growth.elems_map]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mq))
    have nested :=  ih site.entry.data (child_valid t v _ (focused h t x)) t.1 f
    intro z
    change (_ ∈ writeRoots (h+1) next.result child.2 → _ ∈ allSites (h+1) next.result) ∧ (z ∈ allSites (h+1) next.result → z ∈ writeRoots (h+1) next.result child.2 ∨ z ∈ sites (h+1) t)
    have form : z ∈ allSites (h+1) next.result ↔ _ := forest_form p t.1 child.1 ps z
    simp only [mem_writeRoots,form]
    constructor
    · rintro (top|below)
      · exact Or.inl top
      · exact Or.inr (middle _ ((nested z).1 below))
    · rintro (top|⟨c,hc,sub⟩)
      · exact Or.inl (Or.inl top)
      · rw [seq] at hc
        have carry (which : c ∈ pos.left ∨ c ∈ pos.right) : z ∈ sites (h+1) t :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,fromOld c which,sub⟩)
        rcases List.mem_append.mp hc with m|r
        · rcases List.mem_append.mp m with l|center
          · exact Or.inr (carry (.inl l))
          · rw [Growth.elems_map] at center
            obtain ⟨q,hq,rfl⟩ := List.mem_map.mp center
            rw [entry_data] at sub
            rcases (nested z).2 (List.mem_flatMap.mpr ⟨q,hq,sub⟩) with kept|prior
            · exact .inl (.inr kept)
            · exact .inr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨site.entry,focused h t x,prior⟩))
        · exact Or.inr (carry (.inr r))

end DCH.IntervalTree.BTree.Addressed
