module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedCommit
public import DCH.Unified.Merger.DisjointCoreBack.Rim
import Mathlib.Tactic

/-! Substituting the delivered locator addresses into the old padded hull makes the two pivot neighbors an inclusive interval, even for an empty report. -/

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

def Edited (old current : Data) (pivot : ℕ) (middle : List ℕ) :=
  ∃ l r, old.hull.map Loc.addr = l ++ pivot :: r ∧ current.hull.map Loc.addr = l ++ middle ++ r

theorem Interval.sublist (iv : Interval z v ps x) :
    (z.pre :: (Hull.ids v ps ++ [z.post])).Sublist (x.hull.map Loc.addr) := by
  obtain ⟨l,r,sp⟩ := iv
  rw [sp]
  exact (List.sublist_append_left (z.pre :: (Hull.ids v ps ++ [z.post])) r).trans
    (by simp)

private theorem same_prefix {l r left right : List ℕ} {n : ℕ}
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

theorem Edited.interval {pivot : ℕ} (edit : Edited x y pivot (Hull.ids v ps))
    (nd : (x.hull.map Loc.addr).Nodup)
    (pos : ∃ l r, x.hull.map Loc.addr = l ++ z.pre :: pivot :: z.post :: r) :
    Interval z v ps y := by
  obtain ⟨a,b,old,now⟩ := edit
  obtain ⟨l,r,cut⟩ := pos
  have hit : x.hull.map Loc.addr = (l ++ [z.pre]) ++ pivot :: z.post :: r := by simp [cut]
  have pair := same_prefix (old ▸ nd) (old.symm.trans hit)
  exact ⟨l,r,by simp [now,pair.1,pair.2]⟩

def Endpoints (x y : Data) : Prop :=
  (x.hull.map Loc.addr).take 3 = (y.hull.map Loc.addr).take 3 ∧
    (x.hull.map Loc.addr).reverse.take 3 = (y.hull.map Loc.addr).reverse.take 3

variable {u' : Point → ℕ} {p : Point} {d : Directory} {G : Finset Point}

theorem edited_of_rim (old : Logical x I H u) (rim : RimRows I J p u u' y)
    (stable : Endpoints x y) :
    Edited x y (u p) (Hull.ids (values d J G u') (delivered I J p)) := by
  obtain ⟨a,b,c,d₀,e,f,_,_,first⟩ := old.publicOrder
  obtain ⟨a',b',c',d',e',f',l,m,r,pre,post,past,step,_,lo,hi,_,_,mid⟩ := rim.splice
  have next : y.hull.map Loc.addr = [a'.addr,b'.addr,c'.addr] ++
      (pre.map u ++ (delivered I J p).map u' ++ post.map u) ++ [d'.addr,e'.addr,f'.addr] := by
    simp only [step,List.map_append,lo,mid,hi];rfl
  obtain ⟨start,stop⟩ := stable
  rw [first,next] at start stop
  have edges : [a.addr,b.addr,c.addr] = [a'.addr,b'.addr,c'.addr] := by
    exact start
  have other : [d₀.addr,e.addr,f.addr] = [d'.addr,e'.addr,f'.addr] := by
    simp only [List.reverse_append] at stop
    have same : [f.addr,e.addr,d₀.addr] = [f'.addr,e'.addr,d'.addr] := stop
    simpa using congrArg List.reverse same
  refine ⟨[a.addr,b.addr,c.addr] ++ pre.map u,post.map u ++ [d₀.addr,e.addr,f.addr],?_,?_⟩
  · simp [first,past]
  change y.hull.map Loc.addr = _ ++ (delivered I J p).map u' ++ _
  simp only [next,edges,other,List.append_assoc]

end IndexedHull

end DCH.Unified.Merger.PhysMergerFinal.Finish
