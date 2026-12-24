module

public import DCH.Unified.Merger.DirectLinks.Paint
public import DCH.Unified.Merger.DirectLinks.Twins
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Paint

def Away (xs : List Site) := ∀ a ∈ xs,
  a.node ∉ addresses xs ∧ a.leaf ∉ addresses xs

def Available (raw h : Rows 10) (xs : List Site) :=
  ∀ a ∈ xs, h.lookup a.addr = raw.lookup a.addr ∧ h.lookup a.cache = raw.lookup a.cache ∧
    h.lookup a.node = raw.lookup a.node ∧ h.lookup a.leaf = raw.lookup a.leaf

variable {raw h g f : Rows 10} {s : State} {xs : List Site} {a : Site} {w z : Word}

theorem Mark.move (m : Mark raw h a w) (l : g.lookup a.addr = h.lookup a.addr)
    (k : g.lookup a.cache = h.lookup a.cache) : Mark raw g a w := by
  obtain ⟨⟨r,v,lr,lv,e⟩,rest⟩ := m
  exact ⟨⟨r,v,l.trans lr,k.trans lv,e⟩,by simpa only [fieldAt,l] using rest⟩

theorem Marks.move (m : Marks raw h w xs)
    (eq : ∀ i ∈ addresses xs, g.lookup i = h.lookup i) : Marks raw g w xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨x,y⟩ := m
    exact ⟨x.move (eq _ (.head _)) (eq _ (.tail _ (.head _))),
      ih y (fun _ t => eq _ (.tail _ (.tail _ t)))⟩

theorem loop_runs (stream : Stream raw z xs) (nd : (addresses xs).Nodup)
    (away : Away xs) (ready : Available raw h xs) (heap : s.heap = h ∪ f)
    (cur : s.reg 10 = front xs) (p : s.reg 12 = start Site.node z xs)
    (q : s.reg 13 = start Site.leaf .nil xs) (nil : s.reg 8 = .nil) :
    ∃ t g, loop.Runs s t (25*xs.length+1) s.size ∧ t.heap = g ∪ f ∧
      Marks raw g (s.reg 11) xs ∧ Stay s t ∧ g.keys = h.keys ∧
      ∀ i, i ∉ addresses xs → g.lookup i = h.lookup i := by
  induction xs generalizing s h with
  | nil =>
    exact ⟨s,h,whileNeq_done (cur.trans nil.symm),heap,trivial,fun _ _ => rfl,rfl,fun _ _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨b,next,n,l,tl⟩ := stream
    obtain ⟨x,y,u,v⟩ := ready a List.mem_cons_self
    change (a.addr :: a.cache :: addresses xs).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have outside (c) (m : c ∈ a::xs) := away c m
    change ∀ c ∈ a::xs, c.node ∉ a.addr :: a.cache :: addresses xs ∧
      c.leaf ∉ a.addr :: a.cache :: addresses xs at outside
    simp only [List.mem_cons,not_or] at outside
    obtain ⟨⟨na,nc,_⟩,la,lc,_⟩ := outside a (.inl rfl)
    obtain ⟨w,j,go,hw,pos,prev,nx,lx,save,mark,keys,pres⟩ :=
      step_runs b heap x y (by rw [u];exact n) (by rw [v];exact l)
        nd.1.1 na nc la lc cur p q
    have same (i) (m : i ∈ addresses xs) : j.lookup i = h.lookup i :=
      pres i (fun e => nd.1.2 (e ▸ m)) (fun e => nd.2.1 (e ▸ m))
    have av : Available raw j xs := by
      intro c m
      obtain ⟨a1,a2,a3,a4⟩ := ready c (.tail _ m)
      obtain ⟨⟨i1,i2,_⟩,i3,i4,_⟩ := outside c (.inr m)
      obtain ⟨ca,cc⟩ := Merge.in_addresses c m
      exact ⟨(same _ ca).trans a1,(same _ cc).trans a2,
        (pres _ i1 i2).trans a3,(pres _ i3 i4).trans a4⟩
    have rest : Away xs := fun c m =>
      ⟨(outside c (.inr m)).1.2.2,(outside c (.inr m)).2.2.2⟩
    obtain ⟨t,k,run,out,marks,keep,sz,frame⟩ :=
      ih tl nd.2.2 rest av hw (pos.trans next) nx lx ((save 8 (by decide)).trans nil)
    rw [prev] at marks
    have ne : s.reg 10 ≠ s.reg 8 := by simp [cur,nil,front]
    refine ⟨t,k,(whileNeq_step ne go run).mono (by rw [List.length_cons];omega)
      (by simpa using go.output_size),out,⟨mark.move (frame _ nd.1.2) (frame _ nd.2.1),marks⟩,
      fun i hi => (keep i hi).trans (save i hi),sz.trans keys,?_⟩
    intro i m
    change i ∉ a.addr :: a.cache :: addresses xs at m
    simp only [List.mem_cons,not_or] at m
    exact (frame _ m.2.2).trans (pres _ m.1 m.2.1)

end Paint

end DCH.Unified.Merger.DirectLinks
