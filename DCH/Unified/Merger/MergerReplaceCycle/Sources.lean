module

public import DCH.Unified.Merger.MergerReplaceCycle.Find
public import DCH.Unified.Merger.MergerReplace.Reclaim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle.Shared
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace Splice CertRefine
open FingerTree24Mut (Step)
open scoped Classical

variable {a b : Cut} {h f : Rows 10}

open CertRefine.Release (Thread ids cache reachable)

variable {d : Directory} {root dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {p : Point} {side : Bool} {xs : List Cell}

private theorem liftThread {g : Rows 10} {k : Cell → ℕ}
    (inc : Seed.Contains g h) (t : Thread g k xs) : Thread h k xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨r,lk,n,p⟩,live,tl⟩ := t
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp live
    exact ⟨⟨r,inc _ _ lk,n,p⟩,Finmap.mem_iff.mpr ⟨v,inc _ _ rd⟩,ih tl⟩

private theorem source {tag : PerturbCmp.Tag} {l raw g : Rows 10} {r : Row}
    (rep : ChainRep d tag (I.side side) xs l) (inc : Seed.Contains l raw)
    (chg : Changed raw g) (more : Seed.Contains g h) (rd : h.lookup root = some r)
    (link : r (Seed.field side) = head xs) (free : root ∉ ids (cache g) xs)
    (thread : Thread g (cache g) xs) (nd : (ids (cache g) xs).Nodup)
    (valid : I.Legal) (inj : Set.InjOn d.base (↑I.points : Set Point)) (mem : p ∈ I.side side) :
    ∃ x, x ∈ xs ∧ x.point = p ∧ Source h root side (d.base p) x.addr (I.side side).length
      (ids (cache g) xs) ∧ ∀ y ∈ xs, y.point = p → y = x := by
  have ordered : (I.side side).Pairwise (fun u v => u.1 < v.1) := by
    cases side
    · change I.left.Pairwise _
      rw [valid.1]; exact upperChain_increasing _
    change I.right.Pairwise _
    rw [valid.2]; exact upperChain_increasing _
  have nodup : (xs.map Cell.point).Nodup := by
    rw [rep.points]; exact ordered.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (rep.points.symm ▸ mem : p ∈ xs.map Cell.point)
  have unique : ∀ y ∈ xs, y.point = x.point → y = x :=
    fun _ my eq => List.inj_on_of_nodup_map nodup my mx eq
  have len : xs.length = (I.side side).length := by simpa using congrArg List.length rep.points
  refine ⟨x,mx,rfl,⟨free,xs,cache g,x,r,rd,link,liftThread more thread,?_,rfl,nd,len,mx,rep.based x mx,rfl,?_⟩,unique⟩
  · intro c m
    obtain ⟨k,w,l,q⟩ := rep.rows c m
    obtain ⟨u,read,eq,_⟩ := chg.2 _ _ (inc _ _ l)
    obtain ⟨v,lk,same,_⟩ := chg.2 _ _ (inc _ _ q)
    have ptr : u 2 = .ptr k := by rw [eq _ (by decide) (by decide)];simp [locatorRow]
    rw [show cache g c = k by simp [cache,read,ptr]]
    exact ⟨⟨u,more _ _ read,by rw [eq _ (by decide) (by decide)];simp [locatorRow]⟩,
      v,c.point.1,more _ _ lk,by rw [same _ (by decide) (by decide)];simp [pointRow]⟩
  intro y my eq
  exact unique y my (inj (Tie.side_in (d:=side) (rep.points ▸ List.mem_map_of_mem my))
    (Tie.side_in mem) ((rep.based y my).symm.trans eq))

def Route (h : Rows 10) (dir root : ℕ) :=
  ∃ i j x y z, h.lookup dir = some x ∧ x 0 = .ptr i ∧
    h.lookup i = some y ∧ y 0 = .ptr j ∧ h.lookup j = some z ∧ z 0 = .ptr root

theorem coreView (rep : MergerRep d dir I loc phi h) :
    ∃ root A B out raw g, Route h dir root ∧ Loaded d I A B raw ∧ Changed raw g ∧
      out ⊆ A ++ B ∧ out.map Cell.point = I.visible ∧ loc = table out ∧ root ∉ g ∧
      Seed.Contains g h ∧ h.lookup root = some (directoryRow (head A) (head B) (head out)) := by
  obtain ⟨index,x,l,r,ls,rs,idx,_,_,dr,dl,n,rfl⟩ := rep.parts
  let H := (r ∪ (l ∪ x)).insert dir (header index ls rs)
  have sub : Seed.Contains x H := by
    intro i row lk
    have more := under dr (under dl lk)
    exact (Finmap.lookup_insert_of_ne _ (fun (e : i = dir) =>
      n (e ▸ Finmap.mem_iff.mpr ⟨_,more⟩))).trans more
  obtain ⟨band,_,_,_,_,bands,forest,_⟩ := idx.parts
  obtain ⟨row,rd,hd⟩ := Dispose.first forest
  obtain ⟨root,_,link,lk,ptr,core,inc⟩ := bands.core
  have route : Route H dir root :=
    ⟨index,band,_,row,link,Finmap.lookup_insert _,by simp [header,directoryRow],
      sub _ _ rd,hd,sub _ _ (forest.contains _ _ lk),ptr⟩
  obtain ⟨A,B,out,raw,g,load,chg,contained,vis,rfl,free,rfl,_⟩ := core.graph
  have more : Seed.Contains g H := by
    intro i v l
    exact sub _ _ (forest.contains _ _ (inc _ _ ((Finmap.lookup_insert_of_ne _
      (fun (e : i = root) => free (e ▸ Finmap.mem_iff.mpr ⟨_,l⟩))).trans l)))
  have headRow := sub _ _ (forest.contains _ _ (inc _ _ (Finmap.lookup_insert _)))
  exact ⟨root,A,B,out,raw,g,route,load,chg,contained,vis,rfl,free,more,headRow⟩

theorem sources (rep : MergerRep d dir I loc phi h) (exposed : p ∈ I.visible)
    (left : p ∈ I.left) (right : p ∈ I.right) :
    ∃ root u v is js, Route h dir root ∧
      Source h root false (d.base p) u I.left.length is ∧
      Source h root true (d.base p) v I.right.length js ∧ List.Disjoint is js ∧
      (loc.locate p = u ∨ loc.locate p = v) := by
  obtain ⟨root,A,B,out,raw,g,route,load,chg,contained,vis,rfl,free,more,headRow⟩ := coreView rep
  obtain ⟨ta,tb,eq,nd⟩ := reachable load chg
  have absent : root ∉ ids (cache g) A ++ ids (cache g) B := by
    rw [← List.mem_toFinset,eq];exact free
  rw [List.mem_append,not_or] at absent
  obtain ⟨na,nb,dis⟩ := List.nodup_append.mp nd
  obtain ⟨a,b,rfl,sep,ca,cb⟩ := load.parts
  obtain ⟨u,_,_,sa,ua⟩ := source (I:=I) (side:=false) ca (fun _ _ => under sep) chg more headRow
    (by simp [Seed.field,directoryRow]) absent.1 ta na rep.legal rep.base_disjoint.2 left
  obtain ⟨v,_,_,sb,ub⟩ := source (I:=I) (side:=true) cb
    (fun _ _ e => (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some e)).trans e)
    chg more headRow (by simp [Seed.field,directoryRow]) absent.2 tb nb rep.legal rep.base_disjoint.2 right
  refine ⟨root,u.addr,v.addr,_,_,route,sa,sb,fun _ i j => dis _ i _ j rfl,?_⟩
  rw [← vis] at exposed
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp exposed
  rw [← table_named vis c m]
  exact (List.mem_append.mp (contained m)).imp
    (fun k => congrArg Cell.addr (ua c k rfl)) (fun k => congrArg Cell.addr (ub c k rfl))

end DCH.Unified.Merger.MergerReplaceCycle.Shared
