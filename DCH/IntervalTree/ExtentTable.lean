module

public import DCH.IntervalTree.AddressWrites
import Mathlib.Tactic

/-! Publish the changed extrema into ordinary RAM fields at the node
addresses. A line's old physical interval is subsequently read in one
dereference, including after root growth or an unrelated subtree split. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Cslib.Algorithms.Lean Set

abbrev Extents := ℕ → Site

def publish (m : Extents) : List Site → Extents
  | [] => m
  | z::zs => Function.update (publish m zs) z.addr z

theorem publish_correct (m : Extents) (changed final previous : List Site) (old : ∀ z ∈ previous, m z.addr=z)
    (unique : (final.map Site.addr).Nodup) (writes : ∀ z ∈ changed, z ∈ final)
    (cover : ∀ z ∈ final, z ∈ changed ∨ z ∈ previous) :
    ∀ z ∈ final, publish m changed z.addr=z := by
  intro z hz
  have aux (cs : List Site) (ok : ∀ z ∈ cs, z ∈ final) (found : z ∈ cs ∨ m z.addr=z) : publish m cs z.addr=z := by
    induction cs with
    | nil => simpa [publish] using found
    | cons a cs ih =>
      by_cases same : z.addr=a.addr
      · have eq : z=a := List.inj_on_of_nodup_map unique hz (ok a List.mem_cons_self) same
        subst a; simp [publish]
      · rw [publish,Function.update_of_ne same]
        apply ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
        exact found.imp_left fun h => (List.mem_cons.mp h).resolve_left (fun eq => same (congrArg Site.addr eq))
  exact aux changed writes ((cover z hz).imp_right (old z))

def putExtent (g : ℕ) (x : ℝ) (s : State) (m : Extents) : TimeM ℕ ((State × List Event) × Extents) :=
  match s.root with
  | .empty =>
    let t : Tree 0 := (s.fresh,x)
    ⟨((⟨.live 0 t,s.fresh+1⟩,[]),Function.update m s.fresh (self 0 t)),8⟩
  | .live h t =>
    let z := growWrites g x s.fresh (s.fresh+1) h t
    let b := z.ret.1
    let (root,records) := match b.result with
      | .one a => (Root.live h a,z.ret.2)
      | .two l r => let p := pair s.fresh l r; (Root.live (h+1) p,self (h+1) p::z.ret.2)
    ⟨((⟨root,b.fresh⟩,b.events),publish m records),z.time+10+4*records.length⟩

theorem putExtent_ok {g : ℕ} (hg : 2≤g) (x : ℝ) (s : State) (v : s.Valid g) (m : Extents)
    (init : ∀ z ∈ s.root.sites, m z.addr=z) :
    let out := putExtent g x s m
    out.ret.1=(add g x s).ret ∧ (∀ z ∈ out.ret.1.1.root.sites, out.ret.2 z.addr=z) ∧
      out.time ≤ (add g x s).time+13*(s.root.forget.height+1)+4 := by
  have ok := (add_valid hg x s v).1.2.1
  cases s with | mk root n =>
    cases root with
    | empty =>
      refine ⟨rfl,?_,by change 8 ≤ 4+13*(0+1)+4; decide⟩
      intro z member; obtain rfl := List.mem_singleton.mp member; simp [putExtent,self,id]
    | live h t =>
      let out := growWrites g x n (n+1) h t
      have ⟨sim,len,time⟩ := growWrites_sim g x n (n+1) h t
      change out.ret.1=_ at sim; change out.ret.2.length≤_ at len; change out.time=_ at time
      have ranges := growWrites_sites hg t v.1 n (n+1) x
      change ∀ z, (z ∈ out.ret.2 → z ∈ allSites h out.ret.1.result) ∧ (z ∈ allSites h out.ret.1.result → z ∈ out.ret.2 ∨ z ∈ sites h t) at ranges
      have replace : ∀ k (t : Tree k), ((sites k t).map Site.addr).Nodup ↔ (labels k t).Nodup := by simp [sites_labels]
      simp only [putExtent,add,←sim]
      rw [show growWrites g x n (n+1) h t = out from rfl]
      change (match (grow g x n (n+1) h t).ret.result with | .one a => Root.live h a | .two a b => .live (h+1) (pair n a b)).labels.Nodup at ok
      cases e : out.ret.1.result with
      | one a =>
        rw [←sim,e] at ok
        have records z := ranges z
        simp only [e,allSites,Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil] at records
        refine ⟨rfl,publish_correct m _ _ _ init ((replace h a).mpr ok) (fun z => (records z).1) (fun z => (records z).2),?_⟩
        change out.time+10+4*out.ret.2.length ≤ _+10+13*(h+1)+4; omega
      | two l r =>
        let p := pair n l r
        have middle (z) : z ∈ allSites h (.two l r) ↔ z ∈ sites h l ∨ z ∈ sites h r := by simp [allSites,Growth.elems]
        have above (z) : z ∈ sites (h+1) p ↔ z=self (h+1) p ∨ z ∈ allSites h (.two l r) := by
          simp [p,pair,sites,subSites,Store.entries,Directory.link,Directory.page,Page.entries,entry_data,middle]
        have writes (z) (mem : z ∈ self (h+1) p::out.ret.2) : z ∈ sites (h+1) p := by
          apply (above z).mpr; exact (List.mem_cons.mp mem).imp_right (fun k => e ▸ (ranges z).1 k)
        have cover (z) (mem : z ∈ sites (h+1) p) : z ∈ self (h+1) p::out.ret.2 ∨ z ∈ sites h t := by
          rcases (above z).mp mem with rfl|below
          · exact Or.inl List.mem_cons_self
          · exact ((ranges z).2 (e ▸ below)).imp_left (List.mem_cons_of_mem _)
        rw [←sim,e] at ok
        refine ⟨rfl,publish_correct m _ _ _ init ((replace (h+1) p).mpr ok) writes cover,?_⟩
        change out.time+10+4*(out.ret.2.length+1) ≤ _+10+13*(h+1)+4; omega

end DCH.IntervalTree.BTree.Addressed
