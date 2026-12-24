module

public import DCH.Merger.Machine.ClippedStitchJoin
public import DCH.Merger.Machine.ClippedStitchScan
import Mathlib.Tactic

/-! Reuse the old exterior rows with their original addresses. The
joined middle and both wings supply every coordinate and both threads
of the new clipped chain. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice

private theorem reuse_thread {h k : Storage} {f : Fin 9} (pre middle post : List ℕ)
    (left : ∃w,Links h f pre.reverse w) (right : Links h f post .nil)
    (little : Links k f (pre.head?.toList++middle) (name post.head?))
    (frame : ∀a∈pre.tail++post,read k a f=read h a f) :
    Links k f (pre.reverse++middle++post) .nil := by
  have tail := right.copy fun a m => frame a (List.mem_append_right _ m)
  have edge : name post.head?=nextAt post .nil := by cases post <;> rfl
  rw [edge] at little
  have inner := (links_append _ post .nil).mpr ⟨little,tail⟩
  cases pre with
  | nil => exact inner
  | cons p ps =>
    obtain ⟨w,original⟩ := left
    rw [List.reverse_cons,links_append] at original
    have retained :=  original.1.copy fun a m => frame a (List.mem_append_left _ (List.mem_reverse.mp m))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
      (links_append ps.reverse (p::(middle++post)) .nil).mpr ⟨retained,inner⟩

private theorem outside_band (l m r : List ℕ) (nd : (l++m++r).Nodup) :
    ∀i∈l.tail++r,i∉l.head?.toList++m := by
  cases l with
  | nil =>
    simp only [List.nil_append,List.tail_nil,List.head?_nil,Option.toList_none] at *
    exact fun i hr hm => (List.nodup_append.mp nd).2.2 i hm i hr rfl
  | cons p ps =>
    simp only [List.cons_append,List.tail_cons,List.head?_cons,Option.toList_some,
      List.mem_cons,List.mem_append,List.nodup_cons,List.nodup_append] at *
    grind

private theorem same_addresses (l m r : List ℕ) (whole : (l.reverse++m++r).Nodup) :
    (l++m++r).Nodup ∧ (r++m.reverse++l).Nodup := by
  have invert := List.nodup_reverse.mpr whole
  simp only [List.reverse_append,List.reverse_reverse,List.append_assoc] at invert
  constructor <;> simp only [List.nodup_append,List.mem_append,List.nodup_reverse,List.mem_reverse] at * <;> grind

private theorem sew_doubly {h : Storage} (l m r : List ℕ) (nd : (l.reverse++m++r).Nodup)
    (fwL : ∃w,Links h 6 l.reverse w) (bwR : ∃w,Links h 1 r.reverse w) (bwL : Links h 1 l .nil) (fwR : Links h 6 r .nil)
    (live : ∀i∈l.head?.toList++m++r.head?.toList,i∈h.keys) :
    Doubly (applyEdits h (stitch l.head? r.head? m)) (l.reverse++m++r) := by
  obtain ⟨nd₁,nd₂⟩ := same_addresses l m r nd
  have edge : (l.head?.toList++m++r.head?.toList).Nodup := by
    have sub (xs : List ℕ) : xs.head?.toList.Sublist xs := by cases xs <;> simp
    exact nd₁.sublist (((sub l).append (List.Sublist.refl m)).append (sub r))
  obtain ⟨front,back,_⟩ := stitch_boundary h _ _ _ edge live
  constructor
  · exact reuse_thread l m r fwL fwR front (fun a x => stitch_frame h _ _ _ a 6 (by intro e;contradiction) (fun _ => outside_band l m r nd₁ a x) (by intro e;contradiction))
  · rw [List.reverse_append,List.reverse_append,List.reverse_reverse,←List.append_assoc]
    apply reuse_thread r m.reverse l bwR bwL back
    intro a mem
    refine stitch_frame h _ _ _ a 1 ?_ (by intro e;contradiction) (by intro e;contradiction)
    intro _
    have no := outside_band r m.reverse l nd₂ a mem
    simp only [List.mem_append,List.mem_reverse,not_or] at *
    exact ⟨no.2,no.1⟩

structure JoinedChain (s : Mem) (base : Finset ℕ) (l c r : List Point) (loc : Point→ℕ) where
  middle : List HullScan.Row
  values : middle.map Prod.snd=c
  private_ : ∀p∈middle,p.1∉base
  samples : ∀p∈middle,Sample s.heap p.1 p.2
  exterior : ∀p∈l++r,Sample s.heap (loc p) p
  unique : ((l.reverse.map loc)++(middle.map Prod.fst)++r.map loc).Nodup
  threads : Doubly s.heap ((l.reverse.map loc)++(middle.map Prod.fst)++r.map loc)

theorem HullScan.hull_at {h} {rows : List HullScan.Row} (hull : HullScan.HullRows h rows) {q : HullScan.Row}
    (m : q∈rows) : Sample h q.1 q.2 := by
  induction rows with
  | nil => contradiction
  | cons p ps ih => rcases List.mem_cons.mp m with rfl|m;exact hull.1;exact ih hull.2.2 m

private theorem joined_sample (h : Storage) {a p} (l r : Option ℕ) (xs : List ℕ) (v : Sample h a p) :
    Sample (applyEdits h (stitch l r xs)) a p := by
  obtain ⟨z,pt,x,y,d⟩ := v
  exact ⟨z,pt,(stitch_frame h l r xs a 3 (by intro e;contradiction) (by intro e;contradiction) (by intro e;contradiction)).trans x,
    (stitch_frame h l r xs a 4 (by intro e;contradiction) (by intro e;contradiction) (by intro e;contradiction)).trans y,(stitch_frame h l r xs a 5 (by intro e;contradiction) (by intro e;contradiction) (by intro e;contradiction)).trans d⟩

theorem scanned_wire (s : Mem) {base l c r loc points} (w : WingPorts s l r loc) (inBase : ∀p∈l++r,loc p∈base)
    (sc : ScannedStitch s base points) (trim : Trimmed sc.result l c r) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,wire.Runs s t (joinWork c.length) s.size ∧
      t.heap=applyEdits s.heap (stitch (l.map loc).head? (r.map loc).head? (trim.middle.map Prod.fst)) ∧
      (∃j : JoinedChain t base l c r loc,j.middle=trim.middle) ∧ t.reg 164=name ((trim.middle.map Prod.fst).getLast?.or (l.map loc).head?) ∧
      ∀j : Reg,j.val<160 → t.reg j=s.reg j := by
  let m := trim.middle.map Prod.fst
  let L := l.map loc
  let R := r.map loc
  have can (x : HullScan.Row) (mem : x∈sc.result) : x∈sc.inputs := List.mem_reverse.mp (sc.ordered.subset mem)
  have fresh (x : HullScan.Row) (mem : x∈sc.result) := sc.separate x.1 (List.mem_map_of_mem (can x mem))
  have coreMem (q : HullScan.Row) (mem : q∈trim.middle) : q∈sc.result := trim.split ▸ List.mem_append_left _ (List.mem_append_right _ mem)
  have ld : (sc.result.map Prod.fst).Nodup :=
    (by simpa using List.nodup_reverse.mpr sc.unique : (sc.inputs.reverse.map Prod.fst).Nodup).sublist (sc.ordered.map Prod.fst)
  rw [trim.split,List.append_assoc,List.map_append] at ld
  have nd := (List.nodup_append.mp ld).2.1
  have midND := (List.nodup_append.mp (by simpa only [List.map_append] using nd)).1
  have lr : (L.reverse++R).Nodup := by simpa only [L,R,List.map_append,List.map_reverse] using w.unique
  have no (i : ℕ) (mid : i∈m) : i∉L++R := by
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp mid
    intro hit
    rw [←List.map_append] at hit
    obtain ⟨p,mem,e⟩ := List.mem_map.mp hit
    exact fresh q (coreMem q qm) (e ▸ inBase p mem)
  have all_ : (L.reverse++m++R).Nodup := by
    simp only [List.nodup_append,List.mem_append,List.mem_reverse] at lr no ⊢
    grind
  have live (p : Point) (m : p∈l++r) := (w.coordinates p m).live
  have headMem (x : ℕ) (ids : List ℕ) (m : x∈ids.head?) : x∈ids := List.mem_of_head? m
  have physical (i : ℕ) (h : i∈L++R) : i∈s.heap.keys := by
    rw [←List.map_append] at h
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp h
    exact live p pm
  have leftLive (i : ℕ) (mem : i∈L.head?) := physical i (List.mem_append_left _ (headMem i _ mem))
  have rightLive (i : ℕ) (mem : i∈R.head?) := physical i (List.mem_append_right _ (headMem i _ mem))
  have allHull := sc.outputList
  have ptr := sc.outputPort
  rw [trim.split] at allHull ptr
  have endSync (cl : Option HullScan.Row) (zs : List Point) (eq : cl.map Prod.snd=zs.head?) : cl.isSome=(zs.map loc).head?.isSome := by
    cases cl <;> cases zs <;> simp_all
  obtain ⟨t,exec,heap,tip,reg⟩ := wire_chain s trim.middle L.head? R.head? trim.leftClone trim.rightClone w.leftHead w.rightHead
    ⟨endSync _ _ trim.leftPoint,endSync _ _ trim.rightPoint⟩ ptr allHull nil_ zero leftLive rightLive nd (by
      intro q hit isHead
      have new_ := fresh q (trim.split ▸ (by rw [List.append_assoc];exact List.mem_append_right _ hit))
      obtain ⟨p,pm,e⟩ := List.mem_map.mp (headMem _ _ isHead)
      exact new_ (e ▸ inBase p (List.mem_append_left _ pm)))
  have scanSample (x : HullScan.Row) (mem : x∈trim.middle) : Sample s.heap x.1 x.2 :=
    (HullScan.hull_at sc.outputList (coreMem x mem))
  have chain := sew_doubly L m R all_ (by simpa only [L,List.map_reverse] using w.leftForward)
    (by simpa only [R,List.map_reverse] using w.rightBackward) w.leftLinks w.rightLinks (by
      intro i mem
      rcases List.mem_append.mp mem with first|last
      · rcases List.mem_append.mp first with left|middle
        · exact leftLive i (Option.mem_toList.mp left)
        · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp middle;exact (scanSample q qm).live
      · exact rightLive i (Option.mem_toList.mp last))
  have len : trim.middle.length=c.length := by simpa only [List.length_map] using congrArg List.length trim.core
  exact ⟨t,len ▸ exec,heap,⟨⟨trim.middle,trim.core,fun q qm => fresh q (coreMem q qm),
    fun q qm => heap ▸ joined_sample _ _ _ _ (scanSample q qm),fun p pm => heap ▸ joined_sample _ _ _ _ (w.coordinates p pm),
    by simpa only [L,R,m,List.map_reverse] using all_,by simpa only [heap,L,R,m,List.map_reverse] using chain⟩,rfl⟩,tip,reg⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
