module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RimSteps
public import DCH.Unified.Merger.DisjointCoreBack.Rim
import Mathlib.Tactic

/-! The sewn edges of a padded hull replace exactly the old two pivot edges. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace IndexedHull

open Hull (Edge Field PointAt Frame)
variable {x : Data} {j : Bypasses} {s : Mem} {h f g : Heap} {a b c : ℕ}
  {es : List Edge} {zs : List Job}

open PerturbCmp
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {I J : Inputs} {H : Finset Point} {u : Point → ℕ} {t : Params} {l r : Loc}
  {z : Hull.Window} {v : TieBookWrapper.Data} {ps : List Point} {o : OwnerRec}
  {root : ℕ} {y : Data}
  {tab : IncidentTable} {i : IncidentRec}

open TieBookWrapper (values delivered)
open DCH.JoinDelete.Physical (Directory)

private theorem exchange {l r left right : List ℕ} {n : ℕ}
    (nd : (l ++ n :: r).Nodup) (cut : l ++ n :: r = left ++ n :: right) :
    l = left ∧ r = right := by
  have idx (a b : List ℕ) (ok : (a ++ n :: b).Nodup) : (a ++ n :: b).idxOf n = a.length := by
    have free : n ∉ a := fun m => (List.nodup_append.mp ok).2.2 _ m _ List.mem_cons_self rfl
    simp [List.idxOf_append,free]
  have second := cut ▸ nd
  have len := ((idx _ _ nd).symm.trans (congrArg (List.idxOf n) cut)).trans (idx _ _ second)
  have l0 : l = left := by
    have t := congrArg (List.take l.length) cut
    rw [List.take_left,len,List.take_left] at t
    exact t
  subst left
  exact ⟨rfl,(List.cons.inj (List.append_cancel_left cut)).2⟩


variable {name : Point → ℕ} {p : Point} {D : Directory} {G : Finset Point}
  {w : Loc} {left right : Word}

theorem splice_links
    (line : Hull.Line h z.pre z.post (Hull.ids (values D J G name) (delivered I J p)))
    (rim : Updated x y z D I J H G p u name)
    (pos : ∃ l r, x.hull.map Loc.addr = l ++ z.pre :: u p :: z.post :: r)
    (old : (x.hull.map Loc.addr).Nodup) (nd : (y.hull.map Loc.addr).Nodup)
    (free : w.addr ≠ z.root)
    (oldLinks : if w.addr = u p then left = .nil ∧ right = .nil else x.hullLinks w left right)
    (lft : Field h w.addr 8 left) (rgt : Field h w.addr 9 right) :
    ∃ q r, y.hullLinks w q r ∧ Field (z.heap (values D J G name) (delivered I J p) h) w.addr 8 q ∧
      Field (z.heap (values D J G name) (delivered I J p) h) w.addr 9 r := by
  let m := Hull.ids (values D J G name) (delivered I J p)
  let edges := Hull.chain z.pre z.post m
  obtain ⟨l,r,was⟩ := pos
  have now : y.hull.map Loc.addr = l ++ z.pre :: (m ++ z.post :: r) := by
    obtain ⟨a,b,past,step⟩ := rim.2.2.1
    have eq : x.hull.map Loc.addr = (l ++ [z.pre]) ++ u p :: z.post :: r := by simp [was]
    obtain ⟨h₀,h₁⟩ := exchange (past ▸ old) (past.symm.trans eq)
    simp [step,h₀,h₁,m]
  have orig : left = (cleared (x.hull.map Loc.addr) (u p) w.addr).1 ∧
      right = (cleared (x.hull.map Loc.addr) (u p) w.addr).2 := by
    split at oldLinks
    next e => simpa [cleared,e] using oldLinks
    next e => simpa [cleared,e] using links_eq.mp oldLinks
  refine ⟨_,_,links_eq.mpr ⟨rfl,rfl⟩,?_,?_⟩
  · by_cases m₀ : w.addr ∈ edges.map Prod.snd
    · obtain ⟨e,em,hit⟩ := List.mem_map.mp m₀
      rw [←hit,(chain_words em nd now).2]
      exact (line.links em).2.keep (.inl (hit.symm ▸ free))
    have neg := m₀
    rw [show edges = Hull.chain z.pre z.post m from rfl,(Hull.ends z.pre z.post m).2] at neg
    obtain ⟨outside,neq⟩ := not_or.mp (mt List.mem_append.mpr neg)
    rw [← (exterior old nd was now outside).1 (fun e => neq (List.mem_singleton.mpr e)),←orig.1]
    exact (lft.sew (es:=edges) (fun e mem => ⟨.inr (by decide),.inl (fun h => m₀
      (List.mem_map.mpr ⟨e,mem,h.symm⟩))⟩)).keep (.inl free)
  by_cases m₀ : w.addr ∈ edges.map Prod.fst
  · obtain ⟨e,em,hit⟩ := List.mem_map.mp m₀
    rw [←hit,(chain_words em nd now).1]
    exact (line.links em).1.keep (.inl (hit.symm ▸ free))
  have neg := m₀
  rw [show edges = Hull.chain z.pre z.post m from rfl,(Hull.ends z.pre z.post m).1] at neg
  obtain ⟨neq,outside⟩ := not_or.mp (mt List.mem_cons.mpr neg)
  rw [← (exterior old nd was now outside).2 neq,←orig.2]
  exact (rgt.sew (es:=edges) (fun e mem => ⟨.inl (fun h => m₀
    (List.mem_map.mpr ⟨e,mem,h.symm⟩)),.inr (by decide)⟩)).keep (.inl free)

end IndexedHull
end DCH.Unified.Merger.PhysMergerFinal.Finish
