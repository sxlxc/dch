module
public import DCH.Unified.Merger.DisjointCore.PlaceStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Placement
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}

def first (xs : List Loc) := front (xs.map Loc.addr)

def Path (h : Heap) : List Loc → Prop
  | [] => True
  | v::ws => (∃ r, h.lookup v.addr = some r ∧ r 1 = first ws) ∧ Path h ws

theorem path {b : Bool} (lane : Lane x h b) {ys : List Loc}
    (eq : x.lane b = ys ++ xs) : Path h xs := by
  induction xs generalizing ys with
  | nil => trivial
  | cons v ws ih =>
    have len : ys.length < (x.lane b).length := by simp [eq]
    have at_ : (x.lane b)[ys.length] = v := by simp [eq]
    have next_ : next ((x.lane b).map Loc.addr) ys.length = first ws := by
      rw [eq,List.map_append,next,first,front,List.getElem?_append_right (by simp)]
      simp [List.head?_eq_getElem?]
    obtain ⟨_,_,_,_,_,_,lk⟩ := lane.cells _ len
    rw [at_] at lk
    exact ⟨⟨_,lk,next_⟩,ih (ys:=ys++[v]) (by simp [eq])⟩

def build := repeatWhileNeq 0 8 8 (push.toRoutine 8)
def release := repeatWhileNeq 0 8 8 (pop.toRoutine 8)

theorem preserved.trans {y t} (a : preserved s y) (b : preserved y t) : preserved s t :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.trans a.2.2⟩

def Blank (vs : Finset Loc) (tab : IncidentTable) := ∀ v ∈ vs, tab v = .blank (tab v).addr

theorem build_runs (graph : Graph x root h) (lk : Path h xs) (sub : xs ⊆ x.all)
    (nd : xs.Nodup) (d : ∀ v ∈ xs, v ∉ vs) (old : ∀ w ∈ vs, w ∈ x.all)
    (a : Placement h g vs tab) (blank : Blank vs tab)
    (sp : Split s.heap g f) (cur : s.reg 0 = first xs) (nil : s.reg 8 = .nil) :
    ∃ t g' next_, build.Runs s t (15*xs.length+1) (s.size+xs.length) ∧ Split t.heap g' f ∧
      Placement h g' (xs.toFinset ∪ vs) next_ ∧ Blank (xs.toFinset ∪ vs) next_ ∧ preserved s t := by
  induction xs generalizing s g vs tab with
  | nil =>
    simp only [List.toFinset_nil,Finset.empty_union]
    exact ⟨_,_,_,whileNeq_done (cur.trans nil.symm),sp,a,blank,rfl,rfl,rfl⟩
  | cons v xs ih =>
    obtain ⟨⟨r,rd,e⟩,tail⟩ := lk
    obtain ⟨fr,n⟩ := List.nodup_cons.mp nd
    have m := sub List.mem_cons_self
    change s.reg 0 = .ptr v.addr at cur
    obtain ⟨y,k,i,go,part,b,next_,save⟩ := push_runs a graph old m (d _ List.mem_cons_self) rd sp cur
    have fresh : Blank (insert v vs) (extend tab v (.blank i)) := by
      intro w q
      by_cases eq : w = v
      · subst w;rw [extend,Function.update_self];rfl
      rw [extend,Function.update_of_ne eq]
      exact blank w ((Finset.mem_insert.mp q).resolve_left eq)
    obtain ⟨t,k',u,run,p,layout,empty,kept⟩ := ih (vs:=insert v vs) tail (fun _ j => sub (.tail _ j)) n
      (fun w j e => (Finset.mem_insert.mp e).elim (fun eq => fr (eq ▸ j)) (d w (.tail _ j)))
      (fun w j => (Finset.mem_insert.mp j).elim (fun eq => eq.symm ▸ m) (old w))
      b fresh part (next_.trans e) (save.1.trans nil)
    have sz := go.output_size
    rw [List.toFinset_cons,Finset.insert_union,← Finset.union_insert]
    exact ⟨t,k',u,(whileNeq_step (by simp [cur,nil]) go run).mono
      (by simp only [List.length_cons];omega) (by simp only [List.length_cons];omega),
      p,layout,empty,save.trans kept⟩

theorem release_runs (graph : Graph x root h) (lk : Path h xs) (sub : xs ⊆ x.all)
    (nd : xs.Nodup) (d : ∀ v ∈ xs, v ∉ vs) (old : ∀ w ∈ vs, w ∈ x.all)
    (a : Placement h g (xs.toFinset ∪ vs) tab)
    (sp : Split s.heap g f) (cur : s.reg 0 = first xs) (nil : s.reg 8 = .nil) :
    ∃ t g', release.Runs s t (19*xs.length+1) s.size ∧ Split t.heap g' f ∧
      Placement h g' vs tab ∧ preserved s t := by
  induction xs generalizing s g with
  | nil =>
    simp only [List.toFinset_nil,Finset.empty_union] at a
    exact ⟨_,_,whileNeq_done (cur.trans nil.symm),sp,a,rfl,rfl,rfl⟩
  | cons v xs ih =>
    obtain ⟨⟨r,rd,e⟩,tail⟩ := lk
    obtain ⟨fr,n⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.insert_union] at a
    change s.reg 0 = .ptr v.addr at cur
    obtain ⟨y,k,go,part,b,next_,save⟩ := pop_runs a graph
      (fun w j => (Finset.mem_union.mp j).elim
        (fun q => sub (.tail _ (List.mem_toFinset.mp q))) (old w))
      (sub List.mem_cons_self) (by simp [fr,d v List.mem_cons_self]) rd sp cur
    obtain ⟨t,k',run,p,layout,kept⟩ := ih tail (fun _ j => sub (.tail _ j)) n
      (fun w j => d w (.tail _ j)) b part (next_.trans e) (save.1.trans nil)
    have sz := go.output_size
    exact ⟨t,k',(whileNeq_step (by simp [cur,nil]) go run).mono
      (by simp only [List.length_cons];omega) (by omega),p,layout,save.trans kept⟩

end DCH.Unified.Merger.DisjointCore.Placement
