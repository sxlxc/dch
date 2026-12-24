module

public import DCH.Merger.Machine.RegistrationStep
import Mathlib.Tactic

/-! Merge the fresh occurrence handles of a whole replacement packet,
in its input order. Shared coordinates reuse their pre-existing opposite
handles and caller bases. Each absent coordinate allocates one record. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Register
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def packet (d : Bool) := (body d).repeatUntil 0 2
def touched (src : Cell → Option Old) (xs : List Cell) := xs.flatMap (fun q => writes q (src q))
def newCount (src : Cell → Option Old) (xs : List Cell) := (xs.map fun q => count (src q)).sum
def Separate (src : Cell → Option Old) (xs : List Cell) := xs.Pairwise (fun p q =>
  (reads p (src p)).Disjoint (writes q (src q)) ∧ (reads q (src q)).Disjoint (writes p (src p)))

structure Done (m n : Memory) (d : Bool) (dir : ℕ) (xs : List Cell) (src : Cell → Option Old)
    (assigned : Cell → ℕ) : Prop where
  entries : ∀ q∈xs, Installed n.heap d dir q ((src q).map Old.cell) (assigned q) (base q (src q)) (mark (src q))
  identity : ∀ q∈xs, ∀ z, src q=some z → assigned q=z.handle
  distinct : (xs.map assigned).Nodup
  newIds : ∀ q∈xs, src q=none → assigned q∉m.heap.keys
  patch : Patch m.heap n.heap (touched src xs)
  size : n.heap.keys.card=m.heap.keys.card+newCount src xs
  end_ : n.regs 0=.nil ∧ n.regs 2=.nil ∧ n.regs 9=.ptr dir
  fields : ∀ i f w, f≠side d → f≠2 → read m.heap i f=some w → read n.heap i f=some w

private theorem owns_read (d : Bool) (q : Cell) (o : Option Old) (b : Bool) (v : Cell)
    (occ : (owners d q (o.map Old.cell)).atSide b=some v) : v.addr∈reads q o := by
  cases d <;> cases b <;> cases o <;> simp [owners,Owners.atSide] at occ <;> subst v <;> simp [reads,writes]

private theorem live {d dir h q o} (pre : Prepared h d dir q o) (own : HasPayload h q) :
    ∀ i∈writes q o, i∈h.keys := by
  obtain ⟨_,lk,_⟩ := fetch own.1
  cases o with
  | none => simpa [writes] using (show q.addr∈h.keys from Finmap.mem_of_lookup_eq_some lk)
  | some v =>
    obtain ⟨e,_⟩ := pre.2 v rfl
    obtain ⟨_,lh,_⟩ := fetch e.valid.primary
    simp [writes]
    exact ⟨Finmap.mem_of_lookup_eq_some lk,Finmap.mem_of_lookup_eq_some lh⟩

theorem run (d : Bool) (m : Memory) (dir : ℕ) (xs : List Cell) (src : Cell → Option Old) (cur : m.regs 0=head xs)
    (zero : m.regs 2=.nil) (parent : m.regs 9=.ptr dir) (cx : Chain m.heap 1 xs) (nd : xs.Nodup)
    (prepared : ∀ q∈xs, Prepared m.heap d dir q (src q)) (separate : Separate src xs) :
    ∃ n assigned, (packet d).Runs m n (22*xs.length+1) (m.heap.keys.card+newCount src xs) ∧ Done m n d dir xs src assigned := by
  induction xs generalizing m with
  | nil =>
    exact ⟨m,fun _ => 0,by simpa [packet,newCount] using Fragment.empty (body d) 0 2 m (cur.trans zero.symm),
      by simp,by simp,by simp,by simp,Patch.refl _,by simp [newCount],⟨cur,zero,parent⟩,fun _ _ _ _ _ => id⟩
  | cons p ps ih =>
    let a := handle (src p) m.fresh
    obtain ⟨n,one,step_⟩ := step d m dir p ps (src p) cur parent cx (prepared p List.mem_cons_self)
    have separ := List.pairwise_cons.mp separate
    have away (v : ℕ) (hv : v∈reads p (src p)) : v∉touched src ps := by
      intro mem
      obtain ⟨q,hq,inc⟩ := List.mem_flatMap.mp mem
      exact (separ.1 q hq).1 hv inc
    have original (v : ℕ) (hv : v∈touched src ps) : v∈m.heap.keys := by
      obtain ⟨q,hq,inc⟩ := List.mem_flatMap.mp hv
      exact live (prepared q (.tail _ hq)) (Chain.hasPayload cx (.tail _ hq)) v inc
    have ha : a∉touched src ps := by
      cases h : src p with
      | none => exact fun hv => m.fresh_absent (original _ (by simpa [a,handle,h] using hv))
      | some z => exact away _ (by simp [a,handle,reads,writes,h])
    obtain ⟨k,ids,tail,post⟩ := ih n step_.next step_.zero step_.parent (step_.patch.chain cx.tail) (List.nodup_cons.mp nd).2
      (fun q hq => (prepared q (.tail _ hq)).copy step_.patch (separ.1 q hq).2) separ.2
    let f : Cell → ℕ := Function.update ids p a
    have fself : f p=a := by simp [f]
    have fother (q : Cell) (hq : q∈ps) : f q=ids q := by
      have ne : q≠p := fun e => (List.nodup_cons.mp nd).1 (e ▸ hq)
      simp [f,ne]
    have aln : a∈n.heap.keys := by
      obtain ⟨_,lk,_⟩ := fetch step_.installed.valid.primary
      exact Finmap.mem_of_lookup_eq_some lk
    have inject : a∉ps.map ids := by
      intro mem
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
      cases h : src q with
      | none => exact post.newIds q hq h (eq ▸ aln)
      | some z =>
        have bz := post.identity q hq z h
        apply ha
        exact List.mem_flatMap.mpr ⟨q,hq,by simp [writes,h,←bz,eq]⟩
    have lower : m.heap.keys ⊆ n.heap.keys := by
      intro i hi
      obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hi))
      obtain ⟨_,lk',_⟩ := fetch (step_.patch.payload i 0 (r 0) (.inl rfl) (by simp [FingerTree.Code.read,lk]))
      exact Finmap.mem_of_lookup_eq_some lk'
    have front := Fragment.again (body d) 0 2 (by simp [cur,head,zero]) one tail
    refine ⟨k,f,front.weaken ?_ ?_,?_,?_,?_,?_,step_.patch.trans post.patch,?_,post.end_,fun i f w off back rd => post.fields i f w off back (step_.fields i f w off back rd)⟩
    · simp only [List.length_cons];omega
    · have sz := step_.size
      change max (max (max m.heap.keys.card (m.heap.keys.card+count (src p))) n.heap.keys.card)
        (n.heap.keys.card+newCount src ps)≤m.heap.keys.card+(count (src p)+newCount src ps)
      omega
    · intro q h
      rcases List.mem_cons.mp h with rfl|hq
      · rw [fself];exact step_.installed.copy post.patch ha (fun b v hv => away _ (owns_read d q (src q) b v hv))
      · rw [fother q hq];exact post.entries q hq
    · intro q h z hz
      rcases List.mem_cons.mp h with rfl|hq
      · simp [fself,a,handle,hz]
      · rw [fother q hq];exact post.identity q hq z hz
    · have eq : ps.map f=ps.map ids := List.map_congr_left fother
      simpa [eq,fself,inject] using post.distinct
    · intro q h hz
      rcases List.mem_cons.mp h with rfl|hq
      · simpa [fself,a,handle,hz] using m.fresh_absent
      · rw [fother q hq];exact fun hit => post.newIds q hq hz (lower hit)
    · rw [post.size,step_.size];simp [newCount,Nat.add_assoc]

end DCH.Merger.Physical.SharedHandle.Register
