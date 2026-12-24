module

public import DCH.Unified.Merger.MergerBands.Sound
public import DCH.Unified.Merger.MergerBands.Vertices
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

namespace Banks
theorem put_right {m n : ℕ} (a : Fin m → Word) (b : Fin n → Word) (h : Rows 10)
    (dst : Fin n) (w : Word) :
    (store a b h).put (right m n dst) w = store a (Function.update b dst w) h := by
  suffices ((store a b h).put (right m n dst) w).reg =
      (store a (Function.update b dst w) h).reg from congrArg (fun r => Store.mk r h) this
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have ne : Fin.castAdd n j ≠ right m n dst := by
      intro e
      have eq := congrArg Fin.val e
      change j.val = m + dst.val at eq
      omega
    simp [Store.put,ne]
  change ((store a b h).put (right m n dst) w).reg (right m n j) = _
  by_cases e : j = dst
  · subst j; rw [show Fin.natAdd m dst = right m n dst from rfl];simp [Store.put]
  rw [show Fin.natAdd m j = right m n j from rfl]
  simp [Store.put,e,show right m n j ≠ right m n dst from fun eq => e ((right m n).injective eq)]
end Banks

namespace Renew
open SymbolicCreate

/-- A cursor ranges over persistent tagged records. Its scan wrapper
cells are allocated only while this window is being processed. -/
structure Cursor (base : Rows 10) (p : Word) (vs : List TaggedPoint) : Prop where
  points : ∃ xs : List Patch.Entry, Spine 4 base p (xs.map Prod.fst) ∧
    (∀ x ∈ xs, TaggedPointRow base x.1 x.2) ∧ xs.map Prod.snd = vs

theorem Cursor.project {base : Rows 10} {s : Mem} {vs : List TaggedPoint}
    (a : Cursor base (s.reg 0) vs) (inc : HeapSub base s.heap) :
    ∃ t g ads, Vertices.routine.Runs s t (26*vs.length+11) (s.size+vs.length) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ g.keys = ads.toFinset ∧ ads.Nodup ∧
      ads.length = vs.length ∧ Spine 2 g (t.reg 0) ads ∧
      t.reg 0 = Arena.front ads .nil ∧ PtCells base g vs ads := by
  obtain ⟨xs,path,pts,rfl⟩ := a.points
  have src : Spine 4 s.heap (s.reg 0) (xs.map Prod.fst) := by
    apply path.mono
    intro i m
    obtain ⟨r,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (path.mem_keys _ m))
    exact (inc _ _ l).trans l.symm
  rw [List.length_map]
  exact Vertices.routine_runs src pts

abbrev Port := Fin 16 → Word
abbrev Regs := 16 + (16 + (16 + CreateRegs))
def port (i : Fin CreateRegs) := Banks.right 16 CreateRegs i
def args (v m b : Port) (d : Fin CreateRegs → Word) (h : Rows 10) : Store Regs 10 :=
  Banks.store v (Banks.store m (Banks.store b d h).reg h).reg h

structure Local (v m b : Port) (d : Fin CreateRegs → Word) (h : Rows 10)
    (w : Window) (base : Rows 10) : Prop where
  guards : ∃ a ads, h = a ∪ base ∧ a.Disjoint base ∧ a.keys = ads.toFinset ∧ ads.Nodup ∧
    ads.length = w.guards.length ∧ Spine 3 a (d cInGuards) ads ∧
    d cInGuards = Arena.front ads .nil ∧ GuardCells base a w.guards ads
  markers : Cursor base (m 0) w.markers
  vertices : Cursor base (v 0) w.vertices
  bands : Gaps.Bands base (b 0) w.gaps

def localRoutine : Routine Regs 10 :=
  Banks.feed Vertices.routine (Banks.feed Vertices.routine fromBands 0 (port cInMarkers))
    0 (Banks.right 16 _ (port cInVertices))

def localRate := rate + 30

theorem localRoutine_runs {v m b : Port} {d : Fin CreateRegs → Word} {h base : Rows 10}
    {w : Window} (a : Local v m b d h w base) :
    ∃ (v' m' u : Mem) (t : Machine) (l r : Rows 10),
      localRoutine.Runs (args v m b d h) (args v'.reg m'.reg u.reg t.reg t.heap)
        ((w.size+1)*localRate) (h.keys.card+4*w.size) ∧ Installed t w base l r := by
  obtain ⟨⟨g,gs,eq,dg,kg,ng,lg,pg,hg,cg⟩,markers,vertices,bands⟩ := a
  have inc : HeapSub base h := by rw [eq];exact heapSub_union_right dg
  obtain ⟨x,j,xs,rx,hx,dx,kx,nx,lx,px,fx,cx⟩ := Cursor.project (s:=⟨v,h⟩) vertices inc
  change x.heap = j ∪ h at hx
  change j.Disjoint h at dx
  have more : HeapSub h x.heap := by rw [hx];exact heapSub_union_right dx
  obtain ⟨y,k,ys,ry,hy,dy,ky,ny,ly,py,fy,cy⟩ :=
    Cursor.project (s:=⟨m,x.heap⟩) markers (inc.trans more)
  change y.heap = k ∪ x.heap at hy
  change k.Disjoint x.heap at dy
  let d₁ := Function.update d cInVertices (x.reg 0)
  let d₂ := Function.update d₁ cInMarkers (y.reg 0)
  have guard : d₂ cInGuards = d cInGuards := by
    simp only [d₂,d₁,Function.update_of_ne (cReg_ne (by decide : (0 : Fin 10) ≠ 1)),
      Function.update_of_ne (cReg_ne (by decide : (0 : Fin 10) ≠ 2))]
  have marker : d₂ cInMarkers = y.reg 0 := Function.update_self ..
  have vertex : d₂ cInVertices = x.reg 0 := by
    rw [show d₂ cInVertices = d₁ cInVertices from Function.update_of_ne
      (cReg_ne (by decide : (2 : Fin 10) ≠ 1)) _ _,show d₁ cInVertices = _ from Function.update_self ..]
  have dj := dx
  have dk := dy
  rw [eq,rows_disjoint_union_right] at dj
  rw [hx,eq,rows_disjoint_union_right,rows_disjoint_union_right] at dk
  have dis := rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dk.2.1,rows_disjoint_comm dj.1⟩
  have next : HeapSub x.heap y.heap := by rw [hy];exact heapSub_union_right dy
  have ready : Prepared ⟨b,y.heap⟩ d₂ w base := by
    refine ⟨⟨g ∪ (k ∪ j),?_,?_,?_,.cons dis kg ng ?_ (.cons dk.1 ky ny ?_ ?_)⟩,
      ⟨gs,guard.trans hg,cg.mono (HeapSub.refl base) ?_⟩,
      ⟨ys,marker.trans fy,cy.mono (HeapSub.refl base) ?_⟩,
      ⟨xs,vertex.trans fx,cx.mono (HeapSub.refl base) ?_⟩,bands⟩
    · change y.heap = _
      rw [hy,hx,eq,← rows_union_assoc j,rows_union_comm dj.1,rows_union_assoc g,← rows_union_assoc k g,
        rows_union_comm dk.2.1]
      simp only [rows_union_assoc]
    · exact rows_disjoint_union_left.mpr ⟨dg,rows_disjoint_union_left.mpr ⟨dk.2.2,dj.2⟩⟩
    · rw [rows_union_card dis,rows_union_card dk.1,kg,ky,kx,List.toFinset_card_of_nodup ng,
        List.toFinset_card_of_nodup ny,List.toFinset_card_of_nodup nx,lg,ly,lx];omega
    · change Spine 3 g (d₂ cInGuards) gs; rw [guard];exact pg
    · change Spine 2 k (d₂ cInMarkers) ys; rw [marker];exact py
    · have last : Blocks (fun i => d₂ (cReg i)) [(2,2)] (j ∪ ∅) :=
        .cons (fun _ _ z => Finmap.notMem_empty z) kx nx (by
          change Spine 2 j (d₂ cInVertices) xs;rw [vertex];exact px) .nil
      simpa using last
    · exact (show HeapSub g h by rw [eq];exact heapSub_union_left _ _).trans (more.trans next)
    · change HeapSub k y.heap;rw [hy];exact heapSub_union_left _ _
    exact (show HeapSub j x.heap by rw [hx];exact heapSub_union_left _ _).trans next
  obtain ⟨u,t,l,r,go,out⟩ := fromBands_runs ready
  have mid : (Banks.store b d₁ y.heap).put (port cInMarkers) (y.reg 0) =
      Banks.store b d₂ y.heap := Banks.put_right ..
  rw [← mid] at go
  have r₁ := Banks.feed_runs (b:=(Banks.store b d₁ y.heap).reg) 0 (port cInMarkers) ry go
  have first : (Banks.store m (Banks.store b d h).reg x.heap).put
      (Banks.right 16 _ (port cInVertices)) (x.reg 0) =
      Banks.store m (Banks.store b d₁ y.heap).reg x.heap := by
    rw [Banks.put_right]
    have eq' := congrArg Store.reg (Banks.put_right b d h cInVertices (x.reg 0))
    exact congrArg (fun f => Banks.store m f x.heap) eq'
  change (Banks.feed Vertices.routine fromBands 0 (port cInMarkers)).Runs
    (Banks.store m (Banks.store b d₁ y.heap).reg x.heap) _ _ _ at r₁
  rw [← first] at r₁
  have r₂ := Banks.feed_runs (b:=(Banks.store m (Banks.store b d h).reg x.heap).reg)
    0 (Banks.right 16 _ (port cInVertices)) rx r₁
  have xsz : x.size ≤ h.keys.card+w.vertices.length := rx.output_size
  have ysz : y.size ≤ x.size+w.markers.length := ry.output_size
  have le : w.vertices.length+w.markers.length ≤ w.size := by unfold Window.size;omega
  refine ⟨x,y,u,t,l,r,r₂.mono ?_ ?_,out⟩
  · rw [localRate,Nat.mul_add];omega
  change max (h.keys.card+w.vertices.length) (max x.size
    (max (x.size+w.markers.length) (max y.size (y.size+3*w.size)))) ≤ _
  omega

end Renew
end DCH.Unified.Merger.MergerBands
