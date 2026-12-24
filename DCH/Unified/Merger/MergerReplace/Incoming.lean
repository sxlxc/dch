module

public import DCH.Unified.Merger.MergerReplace.WirePair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Wire
open Splice
open CertRefine.Release (Thread ids)

def Edge (h : Rows 10) (root : ℕ) (side : Bool) (i : ℕ) :=
  ∃ c : Cut, c.victim = i ∧ c.Stored h ∧
    ((c.old 6 = .nil ∧ c.parent = root ∧ c.field = Seed.field side) ∨
      (c.old 6 = .ptr c.parent ∧ c.field = 1))

def Access (h : Rows 10) (root : ℕ) (I : Inputs) (loc : LocatorTable) :=
  ∀ p ∈ I.visible, ∃ side, p ∈ I.side side ∧ Edge h root side (loc.locate p)

def Attached (h : Rows 10) (band : ℕ) (I : Inputs) (loc : LocatorTable) :=
  ∃ root r, h.lookup band = some r ∧ r 0 = .ptr root ∧ Access h root I loc

def Wired (h : Rows 10) (dir : ℕ) (I : Inputs) (loc : LocatorTable) :=
  ∃ x y band root, h.lookup dir = some x ∧ x 0 = .ptr root ∧
    h.lookup root = some y ∧ y 0 = .ptr band ∧ Attached h band I loc

variable {h g : Rows 10} {root i band : ℕ} {side : Bool} {I : Inputs} {loc : LocatorTable}

theorem Edge.mono (a : Edge h root side i) (inc : Seed.Contains h g) : Edge g root side i := by
  obtain ⟨c,e,b,z⟩ := a
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp b.live
  exact ⟨c,e,⟨inc _ _ b.parent,inc _ _ b.victim,b.target,b.data,
    Finmap.mem_of_lookup_eq_some (inc _ _ lk),b.distinct,b.left,b.right⟩,z⟩

theorem Access.mono (a : Access h root I loc) (inc : Seed.Contains h g) :
    Access g root I loc := by
  intro p m
  obtain ⟨b,k,c⟩ := a p m
  exact ⟨b,k,c.mono inc⟩

theorem Attached.mono (a : Attached h band I loc) (inc : Seed.Contains h g) :
    Attached g band I loc := by
  obtain ⟨i,r,lk,ptr,k⟩ := a
  exact ⟨i,r,inc _ _ lk,ptr,k.mono inc⟩

theorem Edit.thread {k : Cell → ℕ} {xs : List Cell} (a : Edit h g) (t : Thread h k xs) :
    Thread g k xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,lk,x,y⟩,m,tl⟩ := t
    obtain ⟨v,l,same,_⟩ := a.read _ _ lk
    exact ⟨⟨v,l,(same 1 (by decide)).trans x,(same 2 (by decide)).trans y⟩,
      Finmap.mem_keys.mp (a.keys.symm ▸ Finmap.mem_keys.mpr m),ih tl⟩

theorem incoming {xs : List Cell} {k : Cell → ℕ} {w : Word} {j : ℕ} {v : Row} {f : Fin 10}
    (a : Prev h w xs) (t : Thread h k xs) (nd : (ids k xs).Nodup)
    (lk : h.lookup j = some v) (target : v f = head xs) (away : j ∉ ids k xs)
    (start : (w = .nil ∧ j = root ∧ f = Seed.field side) ∨ (w = .ptr j ∧ f = 1)) :
    ∀ c ∈ xs, Edge h root side c.addr := by
  induction xs generalizing w j v f with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨⟨r,l,b⟩,tl⟩ := a
    obtain ⟨⟨z,rd,n,p⟩,live,tail⟩ := t
    obtain rfl := Option.some.inj (rd.symm.trans l)
    change (c.addr :: k c :: ids k cs).Nodup at nd
    change j ∉ c.addr :: k c :: ids k cs at away
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd away
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨⟨j,f,x.addr,k x,v,z⟩,rfl,⟨lk,rd,target,p,live,nd.1.1,away.1,away.2.1⟩,?_⟩
      rw [← b] at start
      exact start
    exact ih tl tail nd.2.2 rd n nd.1.2 (.inr ⟨rfl,rfl⟩) x m

theorem access {d : Directory} {a b : Rows 10} {A B out : List Cell} {row : Row}
    (load : Loaded d I A B a) (chg : Changed a b) (sub : out ⊆ A ++ B)
    (vis : out.map Cell.point = I.visible) (free : root ∉ b)
    (edit : Edit b g) (left : Prev g .nil A) (right : Prev g .nil B)
    (fields : row 0 = head A ∧ row 1 = head B) :
    Access (g.insert root row) root I (table out) := by
  obtain ⟨ta,tb,keys,nd⟩ := CertRefine.Release.reachable load chg
  have miss : root ∉ CertRefine.Release.ids (CertRefine.Release.cache b) A ++
      CertRefine.Release.ids (CertRefine.Release.cache b) B := by
    rw [← List.mem_toFinset,keys];exact free
  rw [List.mem_append,not_or] at miss
  have la : ∀ j ∈ ids (CertRefine.Release.cache b) A, (g.insert root row).lookup j = g.lookup j :=
    fun _ m => Finmap.lookup_insert_of_ne _ (fun e => miss.1 (e ▸ m))
  have lb : ∀ j ∈ ids (CertRefine.Release.cache b) B, (g.insert root row).lookup j = g.lookup j :=
    fun _ m => Finmap.lookup_insert_of_ne _ (fun e => miss.2 (e ▸ m))
  obtain ⟨na,nb,_⟩ := List.nodup_append.mp nd
  intro q m
  rw [← vis] at m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  rw [← table_named vis c mc]
  rcases List.mem_append.mp (sub mc) with x|x
  · exact ⟨false,by change c.point ∈ I.left; rw [← load.info.1];exact List.mem_map_of_mem x,
      incoming (left.move la) ((edit.thread ta).lift la) na (Finmap.lookup_insert _)
        fields.1 miss.1 (.inl ⟨rfl,rfl,rfl⟩) c x⟩
  exact ⟨true,by change c.point ∈ I.right; rw [← load.info.2.1];exact List.mem_map_of_mem x,
    incoming (right.move lb) ((edit.thread tb).lift lb) nb (Finmap.lookup_insert _)
      fields.2 miss.2 (.inl ⟨rfl,rfl,rfl⟩) c x⟩

end Wire

end DCH.Unified.Merger.MergerReplace
